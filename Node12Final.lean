import Node12Join
import Min12Equiv

noncomputable section
open Set
namespace Selection

def node12Order (d : Bool) : ℝ := if d then 1/16 else 1/4

def node12Fn (d : Bool) (x y : ℝ) : ℝ := hess12Test x y (node12Order d)

def Node12Analytic : Prop := ∀ d, ∃ F, Chart12Extends (node12Fn d) F

def Node12Rounding : Prop := ∀ d, Node12Enclosed d (chart12Table (node12Fn d))

theorem node12_triangle (han : Node12Analytic) (hnum : Node12Rounding)
    {x y t : ℝ} (hx : x ∈ Ioc (0:ℝ) (23/12)) (hy : y ∈ Ioc (0:ℝ) 4)
    (hs : x + y < 4) (ht : t ∈ Icc (1/16:ℝ) (1/4)) :
    0 < hess12Test x y t := by
  have h (d : Bool) : 0 < node12Fn d x y := by
    obtain ⟨F,he⟩ := han d
    exact node12_positive he (hnum d) hx hy hs
  exact min12_hess_interval hx.1 hy.1 (by norm_num) (by norm_num) ht (h true) (h false)

open SharpGap
variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

theorem node12_minimum (han : Node12Analytic) (hnum : Node12Rounding)
    (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p) :
    (positiveMasses p).card ≤ 2 := by
  by_contra! h3
  obtain ⟨ht,_,x,hx,y,hy,_,hs,hbad⟩ := gaussian_hess12_obstruction ha hp he hm h3
  exact (node12_triangle han hnum hx hy hs
    (show α-1 ∈ Icc (1/16:ℝ) (1/4) from ⟨by linarith only [ht.1],ht.2⟩)).not_le hbad

theorem node12_global (han : Node12Analytic) (hnum : Node12Rounding)
    (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 := by
  apply node12_minimum han hnum ha hp he
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

end Selection
