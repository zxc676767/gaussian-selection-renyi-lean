import D16Z
import D16Single

noncomputable section
open Real Set
namespace Selection

variable {a b c A B C x y t T : ℝ}

def d16Q (a b c A B C x y t T : ℝ) :=
  (T*t*a^(t-1)-1/A)*(y/x)^2 +
    ((T*t*b^(t-1)-1/B)*(-(1+y/x))^2 + (T*t*c^(t-1)-1/C)*(1:ℝ)^2)

set_option maxHeartbeats 1600000 in
theorem d16_identity (hx : 0 < x) (hy : 0 < y) (hT : 0 < T)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h1 : x = T*a^t-T*b^t) (h2 : y = T*b^t-T*c^t) :
    T*d16Z a b c A B C x y t = -(A*B*C*x^2)*d16Q a b c A B C x y t T := by
  have h3 : (a^t-b^t)/x = 1/T := by
    rw [div_eq_div_iff hx.ne' hT.ne']
    linear_combination -h1
  have h4 : (b^t-c^t)/y = 1/T := by
    rw [div_eq_div_iff hy.ne' hT.ne']
    linear_combination -h2
  dsimp only [d16Z,d16Q]
  rw [h3,h4,sub_self,zero_div]
  field_simp
  ring

variable {n : ℕ} {u v : Fin n → ℝ} {i j k : Fin n} {α h η : ℝ}

def d16At (u v : Fin n → ℝ) (i j k : Fin n) (t : ℝ) :=
  let g := deriv (gaussianJ u v)
  d16Z (u i) (u k) (u j) (g (v i)) (g (v k)) (g (v j)) (v i-v k) (v k-v j) t

/-- At a three-label stationary law the paper's diagonal inequality is
equivalent to the nonpositive sign, including the equality case. -/
theorem PriceSolution.d16_iff (hs : PriceSolution α h u v) (ha : 1 < α)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hn : (positiveSupport u).card = 3)
    (hT : 0 < T) (hc : ∀ l ∈ positiveSupport u, v l = η + T * (u l)^(α-1)) :
    diagonalTest α T u v (blockStep u i j 1 ((v k-v j)/(v i-v k))) ↔
      d16At u v i j k (α-1) ≤ 0 := by
  have hij : i ≠ j := fun e => (hjk.trans hki).ne (congrArg u e.symm)
  have hik : i ≠ k := fun e => hki.ne (congrArg u e.symm)
  have hkj : k ≠ j := fun e => hjk.ne (congrArg u e.symm)
  have hi := mem_positiveSupport.mpr ((hj.trans hjk).trans hki)
  have hk := mem_positiveSupport.mpr (hj.trans hjk)
  have hj' := mem_positiveSupport.mpr hj
  have hx := sub_pos.mpr (hs.ordered ha (hj.trans hjk) hki)
  have hy := sub_pos.mpr (hs.ordered ha hj hjk)
  have hg := gaussianJ_deriv_pos hs.law v
  have hz := d16_identity (a := u i) (b := u k) (c := u j) (t := α-1)
    hx hy hT (hg (v i)) (hg (v k)) (hg (v j))
    (by rw [hc i hi,hc k hk]; ring) (by rw [hc k hk,hc j hj']; ring)
  have hpos := mul_pos (mul_pos (mul_pos (hg (v i)) (hg (v k))) (hg (v j))) (sq_pos_of_pos hx)
  unfold diagonalTest
  rw [anchor11_support hj hjk hki hn,Finset.sum_insert (by simp [hij,hik]),
    Finset.sum_insert (by simp [hkj]),Finset.sum_singleton]
  simp only [blockStep,if_pos hi,if_pos hk,if_pos hj',if_true,if_neg hij.symm,if_neg hik.symm,
    if_neg hkj,div_one]
  dsimp only [d16At]
  rw [neg_mul] at hz
  constructor
  · intro hw
    apply le_of_mul_le_mul_left _ hT
    rw [mul_zero,hz]
    exact neg_nonpos.mpr (mul_nonneg hpos.le hw)
  intro hw
  apply le_of_mul_le_mul_left _ hpos
  rw [mul_zero]
  have hle := mul_nonpos_of_nonneg_of_nonpos hT.le hw
  rw [hz] at hle
  exact neg_nonpos.mp hle

end Selection