import Grow18Improve
import Grow18Slopes

/-! Uniform exclusion of all proper faces as the order decreases to one,
provided the width stays away from zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ}

def Grow18Event (S : Set (Fin n → ℝ)) : Prop :=
  ∀ᶠ a in 𝓝[>] (1:ℝ), ∀ p ∈ S, Orbit11Opt false a (entropy a p) p →
    (positiveSupport p).card = n

theorem grow18_local {S : Set (Fin n → ℝ)} (hS : ∀ q ∈ S, Law q)
    (hp : p ∈ S) (hw : 0 < gaussianWidth p) :
    ∃ U ∈ 𝓝[S] p, Grow18Event U := by
  have hl := hS p hp
  by_cases hs : (positiveSupport p).card < n
  · obtain ⟨q,hq,hwq,hg⟩ := grow18_improve hl hw hs
    obtain ⟨m,hm,hm'⟩ := exists_between hg
    let U := {x ∈ S | gaussianWidth q < gaussianWidth x ∧ m < seed18Sum x}
    have hU : U ∈ 𝓝[S] p := by
      have hc : ContinuousWithinAt gaussianWidth S p :=
        ((gaussianWidth_continuous n).mono (fun x hx => hS x hx)) p hp
      exact inter_mem self_mem_nhdsWithin
        (inter_mem (hc (lt_mem_nhds hwq)) ((grow18_continuous n).continuousWithinAt (lt_mem_nhds hm')))
    refine ⟨U,hU,?_⟩
    unfold Grow18Event
    filter_upwards [grow18_ceiling hq hm,self_mem_nhdsWithin] with a ha ha'
    change 1 < a at ha'
    rintro x ⟨hx,hwx,hx'⟩ ho
    have he := grow18_strict (hS _ hx) hq ha' hx'.le ha
    exact (hwx.asymm (gaussian_min_strict ha' ho.1 hq he ho.2.2)).elim
  have hall : positiveSupport p = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa using le_antisymm (show (positiveSupport p).card ≤ n by
      simpa using (positiveSupport p).card_le_univ) (le_of_not_gt hs)
  let U := {x : Fin n → ℝ | ∀ i, 0 < x i}
  have hU : U ∈ 𝓝[S] p := by
    change ∀ᶠ x in 𝓝[S] p, ∀ i, 0 < x i
    apply eventually_all.mpr
    intro i
    have hi := mem_positiveSupport.mp (show i ∈ positiveSupport p by simp [hall])
    exact (continuous_apply i).continuousWithinAt (lt_mem_nhds hi)
  refine ⟨U,hU,Eventually.of_forall ?_⟩
  intro a x hx _
  have he : positiveSupport x = Finset.univ := by
    ext i
    simp [mem_positiveSupport,hx i]
  simp [he]

theorem grow18_compact {S : Set (Fin n → ℝ)} (hc : IsCompact S)
    (hl : ∀ p ∈ S, Law p) (hw : ∀ p ∈ S, 0 < gaussianWidth p) : Grow18Event S := by
  apply hc.induction_on (p := Grow18Event)
  · exact Eventually.of_forall (by simp)
  · intro s t h he
    exact he.mono fun a ha p hp => ha p (h hp)
  · intro s t hs ht
    exact (hs.and ht).mono fun a ha p hp =>
      hp.elim (ha.1 p) (ha.2 p)
  exact fun p hp => grow18_local hl hp (hw p hp)

theorem grow18_away (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    Grow18Event {p : Fin n → ℝ | Law p ∧ ε ≤ gaussianWidth p} := by
  have hs : IsCompact {q : Fin n → ℝ | Law q} := isCompact_stdSimplex (Fin n)
  exact grow18_compact (hs.of_isClosed_subset
      (hs.isClosed.isClosed_le (continuousOn_const (c := ε))
        (gaussianWidth_continuous n)) (fun _ h => h.1))
    (fun _ h => h.1) (fun _ h => hε.trans_le h.2)

end Selection
