import Run18RayLaw
import Bound11Swap

/-! On a full two-mass law any positive power can be priced using
the same offsets. Only the affine coefficients change. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {a b h : ℝ} {i j : Fin n}

theorem ray18_price (hs : PriceSolution a h p v) (ha : 1 < a) (hb : 1 < b)
    (hj : 0 < p j) (hji : p j < p i)
    (ht : ∀ l, 0 < p l → p l = p i ∨ p l = p j) :
    PriceSolution b (entropy b p) p v := by
  have hd := sub_pos.mpr (hs.ordered ha hj hji)
  have he := sub_pos.mpr (rpow_lt_rpow hj.le hji (sub_pos.mpr hb))
  let T := (v i-v j) / (p i^(b-1)-p j^(b-1))
  have hm : T*(p i^(b-1)-p j^(b-1)) = v i-v j := div_mul_cancel₀ _ he.ne'
  obtain ⟨_,_,_,hv⟩ := hs.price
  refine ⟨hs.law,rfl,hs.top,⟨T,v j - T*p j^(b-1),div_pos hd he,?_⟩,hs.mass⟩
  intro k hk
  refine ⟨(hv k hk).1,?_⟩
  rcases ht k hk with h'|h'
  · have heq := le_antisymm (hs.rank_le ha hk h'.le)
      (hs.rank_le ha (hj.trans hji) h'.ge)
    rw [heq,h']
    linarith only [hm]
  have heq := le_antisymm (hs.rank_le ha hk h'.le) (hs.rank_le ha hj h'.ge)
  rw [heq,h']
  ring

theorem ray18_tangent (hs : PriceSolution a h p v) (ha : 1 < a)
    (hj : 0 < p j) (hji : p j < p i) :
    log (p i)-log (p j) < (deriv (gaussianJ p v) (v j)/p j)*(v i-v j) := by
  have hh := hs.ordered ha hj hji
  have hd := ((gaussianJ_differentiable hs.law v (v j)).hasDerivAt.log
    (gaussianJ_pos hs.law v _).ne')
  have hl := (gaussianJ_log_strictConcave hs.law v).slope_lt_of_hasDerivAt
    (mem_univ _) (mem_univ _) hh hd
  rw [slope_def_field,←hs.mass i (hj.trans hji),←hs.mass j hj] at hl
  exact (div_lt_iff₀ (sub_pos.mpr hh)).mp hl

end Selection
