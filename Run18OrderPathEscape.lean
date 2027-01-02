import Run18OrderPathBase
import Run18RareHead
import Run18BandTestHead

/-! Any fixed law of positive entropy at one positive excess order eventually exceeds every prescribed positive normalized mass as the order decreases to one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l : ℕ} {p q : Fin n → ℝ} {a b c d x y u v s t h z w : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem ordpath18_bound [NeZero n] (hp : Law p) (hu : 0 < u)
    (he : entropy (1+u) p = h) (hh : 0 < h) :
    ∃ c < (1 : ℝ), ∀ i, p i ≤ c := by
  obtain ⟨i,hi⟩ := rare18_large hp hu he
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  have hm (k : Fin n) := hj k (Finset.mem_univ _)
  have hj' := ((exp_pos _).trans_le hi).trans_le (hm i)
  refine ⟨p j,?_,hm⟩
  apply ((bandtest18_max hp (lt_add_of_pos_right _ hu) he hj' hm).2).trans_lt
  rw [exp_lt_one_iff]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr (lt_add_of_pos_right _ hu)) hh) (by positivity)

theorem ordpath18_escape (hp : Law p) (hc : c < 1) (ht : ∀ i, p i ≤ c) (hx : 0 < x) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), x < ordpath18M p v := by
  have hv : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  obtain ⟨hm,he⟩ := centerlaw18_path hx hv (tendsto_const_nhds (x:=x))
  have hl := (Real.continuous_exp.tendsto _).comp (tendsto_nhdsWithin_iff.mp he).1.neg
  rw [neg_zero,exp_zero] at hl
  filter_upwards [hm,hl.eventually (lt_mem_nhds hc),(tendsto_nhdsWithin_iff.mp hv).2,
      centerlaw18_d_pos hv] with v hm' hl' hv' hd
  change 0 < v at hv'
  obtain ⟨i,hi⟩ := rare18_large hp hv' rfl
  have ht' := exp_lt_exp.mp ((hi.trans (ht i)).trans_lt hl')
  rw [ordpath18_eq hp hv' rfl,← hm']
  exact centerlaw18_mono hv' hd (neg_lt_neg_iff.mp ht')

end Selection
