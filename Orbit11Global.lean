import Orbit11Local
import Rank8Global

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {α h : ℝ} {p : Fin n → ℝ}

/-- Drop high-rank alternatives to the single-large-coordinate maximum.
Positive entropy also forces full support. -/
def orbit11Upper (n : ℕ) (α h : ℝ) : Set (Fin n → ℝ) :=
  {p | p ∈ orbit11List true n α h ∧ (0 < h →
    (∀ i, 0 < p i) ∧ (rankUpper p ∨ n ≤ rankN (rankU (α-1))))}

/-- Keep the base endpoint and only the exceptional supports allowed
by the rank, entropy and middle-order tests. -/
def orbit11Lower (n : ℕ) (α h : ℝ) : Set (Fin n → ℝ) :=
  {p | p ∈ orbit11List false n α h ∧ ⌈exp h⌉₊ ≤ (positiveSupport p).card ∧
    (smallEnd p ∨ (positiveSupport p).card ≤ 1 + rankN (rankR (α-1))) ∧
    (2 < (positiveMasses p).card →
      (positiveSupport p).card ≤ curve10Limit (α-1) ∧ h < log (curve10Limit (α-1)) ∧
      (1.1 ≤ α → α ≤ 1.25 →
        (positiveSupport p).card = 3 ∧ binary10Edge α binary10C < h ∧ h < log 3))}

theorem orbit11_upper_keep (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (ht : p ∈ orbit11List true n α h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    p ∈ orbit11Upper n α h := by
  refine ⟨ht,fun hh => ⟨gaussian_max_full_support hp ha hh he hm,?_⟩⟩
  exact or_iff_not_imp_left.mpr fun hn => (rank_max_law ha hh hp he hm hn).2.1

theorem orbit11_lower_keep (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (ht : p ∈ orbit11List false n α h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    p ∈ orbit11Lower n α h := by
  have hl := entropy_support_lower_bound hp ha
  rw [he] at hl
  refine ⟨ht,hl,or_iff_not_imp_left.mpr fun hn => (rank_min_law ha hp he hm hn).1,?_⟩
  intro h3
  have hm' : IsLocalMinOn gaussianWidth (full10Face α h p) p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  have hw : ¬(curve10Limit (α-1) < (positiveSupport p).card ∨
      log (curve10Limit (α-1)) ≤ h) := fun h =>
    h3.not_le (gaussian_curve10_ref_window ha hp he h hm').1
  refine ⟨le_of_not_gt (fun e => hw (Or.inl e)),lt_of_not_ge (fun e => hw (Or.inr e)),?_⟩
  intro h₁ h₂
  have hw' : ¬(4 ≤ (positiveSupport p).card ∨ h ≤ binary10Edge α binary10C ∨ log 3 ≤ h) :=
    fun h => h3.not_le (whole10_mid_two h₁ h₂ hp he h hm')
  have hc : (positiveMasses p).card ≤ (positiveSupport p).card := Finset.card_image_le
  have hu : (positiveSupport p).card < 4 := lt_of_not_ge (fun e => hw' (Or.inl e))

  exact ⟨by omega,lt_of_not_ge (fun e => hw' (Or.inr (Or.inl e))),
    lt_of_not_ge (fun e => hw' (Or.inr (Or.inr e)))⟩

theorem orbit11_lower_cover (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    ∃ q ∈ orbit11Lower n α h, ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  have hm' : IsLocalMinOn gaussianWidth (full10Face α h p) p := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact isMinOn_iff.mp hm z ⟨hz.1,hz.2.1⟩
  obtain ⟨q,hq,σ,e⟩ := orbit11_local_min ha hp he hm'
  obtain ⟨hq₁,hq₂⟩ := orbit11_list_feasible ha hq
  have hw := (congrArg gaussianWidth e).trans (gaussianWidth_perm q σ)
  refine ⟨q,orbit11_lower_keep ha hq₁ hq₂ hq ?_,σ,e⟩
  exact isMinOn_iff.mpr fun x hx => hw.symm.trans_le (isMinOn_iff.mp hm x hx)

theorem orbit11_upper_cover (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    ∃ q ∈ orbit11Upper n α h, ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  have hm' : IsLocalMaxOn gaussianWidth (full10Face α h p) p := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact isMaxOn_iff.mp hm z ⟨hz.1,hz.2.1⟩
  obtain ⟨q,hq,σ,e⟩ := orbit11_local_max ha hp he hm'
  obtain ⟨hq₁,hq₂⟩ := orbit11_list_feasible ha hq
  have hw := (congrArg gaussianWidth e).trans (gaussianWidth_perm q σ)
  refine ⟨q,orbit11_upper_keep ha hq₁ hq₂ hq ?_,σ,e⟩
  exact isMaxOn_iff.mpr fun x hx => (isMaxOn_iff.mp hm x hx).trans_eq hw

end Selection
