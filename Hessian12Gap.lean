import Min12Region
import Sweep11Closed

noncomputable section
open Set Real
namespace Selection

/-- Quadratic interpolant in the prices x,0,-y. -/
def hess12S (a b x t : ℝ) := (a^t-b^t)/x
def hess12D (a b c x y t : ℝ) := (hess12S a b x t-hess12S b c y t)/(x+y)

/-- The coefficient in the exact inverse-Hessian test after subtracting the
three derivatives of the interpolating polynomial. The opposite edges of
the first, second and third labels are respectively g, e and f. -/
def hess12Gap (a b c e f g x y t : ℝ) :=
  let s := hess12S a b x t
  let d := hess12D a b c x y t
  g*y^2*(s+d*x) + e*(x+y)^2*(s-d*x) + f*x^2*(s-d*(2*y+x)) -
    t * min12Det e f g * (a^(t-1)*y^2+b^(t-1)*(x+y)^2+c^(t-1)*x^2)

def hess12Test (x y t : ℝ) :=
  hess12Gap (min12A x y) (min12B x y) (min12C x y)
    (min12X x y) (min12Y x y) (min12Z x y) x y t / (x*y*(x+y))^2

variable {a b c e f g x y T t : ℝ}

theorem hess12_slope (hx : 0 < x) (he : x = T*a^t-T*b^t) :
    T * hess12S a b x t = 1 := by
  rw [hess12S,←mul_div_assoc,mul_sub,←he,div_self hx.ne']

theorem hess12_gap (hx : 0 < x) (hy : 0 < y)
    (hx' : x = T*a^t-T*b^t) (hy' : y = T*b^t-T*c^t) (ht : 0 < T)
    (hn : min12Numer e f g x y ≤
      T*t*(a^(t-1)*y^2+c^(t-1)*x^2+b^(t-1)*(x+y)^2)*min12Det e f g) :
    hess12Gap a b c e f g x y t ≤ 0 := by
  have hs := hess12_slope hx hx'
  have hd : hess12D a b c x y t = 0 := by
    have h := mul_left_cancel₀ ht.ne' (hs.trans (hess12_slope hy hy').symm)
    rw [hess12D,h,sub_self,zero_div]
  apply le_of_mul_le_mul_left _ ht
  rw [mul_zero]
  unfold hess12Gap
  dsimp only
  rw [hd]
  unfold min12Numer at hn
  linear_combination hn + (g*y^2+e*(x+y)^2+f*x^2)*hs

variable {n : ℕ} [NeZero n] {p v : Fin n → ℝ} {i j k : Fin n} {α h : ℝ}

set_option maxHeartbeats 1000000 in
theorem PriceSolution.hess12_failure (hs : PriceSolution α h p v) (ha : 1 < α)
    (hn : (positiveSupport p).card = 3) (hj : 0 < p j) (hjk : p j < p k) (hki : p k < p i)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p) :
    hess12Test (v i-v k) (v k-v j) (α-1) ≤ 0 := by
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hij : p i ≠ p j := (hjk.trans hki).ne'
  have hik : i ≠ k := fun h => hki.ne (congrArg p h.symm)
  have hjk' : j ≠ k := fun h => hjk.ne (congrArg p h)
  have hx := sub_pos.mpr (hs.ordered ha hk hki)
  have hy := sub_pos.mpr (hs.ordered ha hj hjk)
  obtain ⟨T,η,ht,hv⟩ := hs.price
  obtain ⟨h1,h2,h3,_⟩ := hs.min12_labels hn hj hjk hki
  have hc := fun l (hl : l ∈ positiveSupport p) => (hv l (mem_positiveSupport.mp hl)).2
  have h := min12_schur (min12_edge_pos (v i) (v j) (v k))
    (min12_edge_pos (v i) (v k) (v j)) (min12_edge_pos (v j) (v k) (v i))
    (hs.min12_test ha hn hi hj hk hij hik hjk' hm hc)
  have hX : min12Edge (v i) (v j) (v k) = min12X (v i-v k) (v k-v j) := by
    rw [min12Edge,min12X,show v i-v k+(v k-v j)=v i-v j by ring]
  have hY : min12Edge (v i) (v k) (v j) = min12Y (v i-v k) (v k-v j) := by
    rw [min12Edge,min12Y,show v i-v k+(v k-v j)=v i-v j by ring]
  have hZ : min12Edge (v j) (v k) (v i) = min12Z (v i-v k) (v k-v j) := by
    rw [min12Edge,min12Z,show v i-v k+(v k-v j)=v i-v j by ring,neg_sub,neg_sub]
  rw [hX,hY,hZ] at h
  unfold hess12Test
  rw [h1,h2,h3]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  refine hess12_gap hx hy ?_ ?_ ht ?_
  · linarith only [(hv i hi).2,(hv k hk).2]
  · linarith only [(hv k hk).2,(hv j hj).2]
  · exact h

end Selection
