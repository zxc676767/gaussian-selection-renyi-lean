import Orbit11Shape
import Orbit11Labels
import GaussianCandidates

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {p v : Fin n → ℝ} {x y z α h : ℝ}

def orbit11Fraction (l : ℕ) (α x y z : ℝ) :=
  if l = 0 then (1:ℝ)/2 else (x^(α-1) - y^(α-1))/(x^(α-1) - z^(α-1))

namespace Orbit11Levels
variable (L : Orbit11Levels p k l m x y z)
include L

theorem fraction (ha : 1 < α) : Orbit11Shape k l m (orbit11Fraction l α x y z) := by
  by_cases hl : l = 0
  · rw [orbit11Fraction,if_pos hl]
    exact ⟨L.left,L.right,by norm_num,by norm_num⟩
  have hzy := Real.rpow_lt_rpow L.pos.le L.low (sub_pos.mpr ha)
  have hyx := Real.rpow_lt_rpow (L.pos.trans L.low).le L.top (sub_pos.mpr ha)
  have hz := sub_pos.mpr (hzy.trans hyx)
  rw [orbit11Fraction,if_neg hl]
  exact ⟨L.left,L.right,div_pos (sub_pos.mpr hyx) hz,
    (div_lt_one hz).mpr (sub_lt_sub_left hzy _)⟩

theorem spread (ha : 1 < α) {T : ℝ} (ht : 0 < T) :
    0 < T * (x^(α-1) - z^(α-1)) :=
  mul_pos ht (sub_pos.mpr (Real.rpow_lt_rpow L.pos.le (L.low.trans L.top) (sub_pos.mpr ha)))

theorem fraction_mul (ha : 1 < α) (hl : l ≠ 0) :
    orbit11Fraction l α x y z * (x^(α-1) - z^(α-1)) = x^(α-1)-y^(α-1) := by
  have hp := sub_pos.mpr (Real.rpow_lt_rpow L.pos.le (L.low.trans L.top) (sub_pos.mpr ha))
  rw [orbit11Fraction,if_neg hl,div_mul_cancel₀ _ hp.ne']

theorem top_price (ha : 1 < α) {T η : ℝ} (ht : 0 < T)
    (htop : ∃ i, 0 < p i ∧ v i = 0)
    (hh : ∀ i, 0 < p i → v i ≤ 0 ∧ v i = η + T * p i ^ (α-1)) :
    η + T * x ^ (α-1) = 0 := by
  obtain ⟨i,hi⟩ := L.exists_a
  obtain ⟨j,hj,h₀⟩ := htop
  have h₁ := hh i (((L.pos.trans L.low).trans L.top).trans_eq hi.symm)
  rw [hi] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hj.le
    (L.upper j) (sub_nonneg.mpr ha.le)) ht.le
  linarith only [h₁.1,h₁.2,h₂,h₀,(hh j hj).2]

theorem offset_price (ha : 1 < α) {T η : ℝ}
    (h₀ : η + T * x ^ (α-1) = 0)
    (hh : ∀ i, 0 < p i → v i ≤ 0 ∧ v i = η + T * p i ^ (α-1))
    (i : Fin n) (hi : 0 < p i) :
    v i = L.block.offsets (orbit11Fraction l α x y z) (T * (x^(α-1)-z^(α-1))) i := by
  rw [(hh i hi).2,Orbit11Block.offsets]
  rcases L.cover i with e|e|e|e
  · rw [e,L.block.vecA (mem_massClass.mpr e)]
    exact h₀
  · rw [e,L.block.vecB (mem_massClass.mpr e)]
    have he := L.fraction_mul ha (fun hl => L.noe_b hl i e)
    rw [mul_left_comm (orbit11Fraction l α x y z) T,he]
    linarith only [h₀]
  · rw [e,L.block.vecC (mem_massClass.mpr e)]
    linarith only [h₀]
  exact (hi.ne' e).elim

theorem offset_ray (ha : 1 < α) (hs : PriceSolution α h p v) :
    ∃ d > 0, p = L.block.ray (orbit11Fraction l α x y z) d ∧
      ∀ i, 0 < p i → v i = L.block.offsets (orbit11Fraction l α x y z) d i := by
  obtain ⟨T,η,ht,hh⟩ := hs.price
  have hv := L.offset_price ha (L.top_price ha ht hs.top hh) hh
  let u := orbit11Fraction l α x y z
  let d := T * (x^(α-1)-z^(α-1))
  have hJ : gaussianJ p v = gaussianJ p (L.block.offsets u d) := by
    have hK : gaussianK p v = gaussianK p (L.block.offsets u d) := by
      ext t
      exact Finset.prod_congr rfl fun i hi => congrArg (fun a => gaussianPhi (t-a))
        (hv i (mem_positiveSupport.mp hi))
    funext w
    simp only [gaussianJ,hK]
  refine ⟨d,L.spread ha ht,?_,hv⟩
  ext i
  by_cases hi : 0 < p i
  · exact (hs.mass i hi).trans (((congrFun hJ _).trans (congrArg
      (gaussianJ p (L.block.offsets u d)) (hv i hi))).trans
        (L.block.ray_score L.support u d (L.support ▸ mem_positiveSupport.mpr hi)))
  have hne : i ∉ L.block.support := by rwa [← L.support,mem_positiveSupport]
  rw [Orbit11Block.ray,L.block.vecZero hne]
  exact le_antisymm (le_of_not_gt hi) (hs.law.1 i)

end Orbit11Levels

end Selection
