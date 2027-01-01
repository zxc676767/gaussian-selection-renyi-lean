import Grow18Renyi

/-! A uniform distance from the boundary of the simplex. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ}

def Full18Interior (S : Set (Fin n → ℝ)) : Prop :=
  ∃ D : ℝ, ∀ᶠ a in 𝓝[>] (1:ℝ), ∀ p ∈ S, Orbit11Opt false a (entropy a p) p →
    ∀ i, exp (-D) ≤ p i

theorem full18_box (hp : ∀ i, 0 < p i) :
    ∃ D : ℝ, ∀ᶠ q in 𝓝 p, ∀ i, exp (-D) ≤ q i := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
  refine ⟨1-log (p j),eventually_all.mpr ?_⟩
  intro i
  have h : exp (-(1-log (p j))) < p j := by
    rw [←lt_log_iff_exp_lt (hp j)]
    linarith
  have hi := h.trans_le (hj i (Finset.mem_univ i))
  exact ((continuous_apply i).continuousAt.eventually (lt_mem_nhds hi)).mono
    (fun q hq => le_of_lt hq)

theorem full18_local {S : Set (Fin n → ℝ)} (hS : ∀ q ∈ S, Law q)
    (hp : p ∈ S) (hw : 0 < gaussianWidth p) :
    ∃ U ∈ 𝓝[S] p, Full18Interior U := by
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
    refine ⟨U,hU,0,?_⟩
    filter_upwards [grow18_ceiling hq hm,self_mem_nhdsWithin] with a ha ha'
    change 1 < a at ha'
    rintro x ⟨hx,hwx,hx'⟩ ho
    have he := grow18_strict (hS _ hx) hq ha' hx'.le ha
    exact (hwx.asymm (gaussian_min_strict ha' ho.1 hq he ho.2.2)).elim
  have hall : positiveSupport p = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa using le_antisymm (show (positiveSupport p).card ≤ n by
      simpa using (positiveSupport p).card_le_univ) (le_of_not_gt hs)
  have hpos : ∀ i, 0 < p i := by
    intro i
    exact mem_positiveSupport.mp (by simp [hall])
  obtain ⟨D,hD⟩ := full18_box hpos
  exact ⟨{q | ∀ i, exp (-D) ≤ q i},mem_nhdsWithin_of_mem_nhds hD,D,
    Eventually.of_forall (fun _ _ h _ => h)⟩

theorem full18_interior {S : Set (Fin n → ℝ)} (hc : IsCompact S)
    (hl : ∀ p ∈ S, Law p) (hw : ∀ p ∈ S, 0 < gaussianWidth p) : Full18Interior S := by
  apply hc.induction_on (p := Full18Interior)
  · exact ⟨0,Eventually.of_forall (by simp)⟩
  · rintro s t h ⟨D,he⟩
    exact ⟨D,he.mono fun a ha p hp => ha p (h hp)⟩
  · rintro s t ⟨D,hs⟩ ⟨E,ht⟩
    refine ⟨max D E,?_⟩
    filter_upwards [hs,ht] with a h k
    intro q hq ho i
    rcases hq with hq|hq
    · exact (exp_le_exp.mpr (neg_le_neg (le_max_left D E))).trans (h q hq ho i)
    exact (exp_le_exp.mpr (neg_le_neg (le_max_right D E))).trans (k q hq ho i)
  exact fun p hp => full18_local hl hp (hw p hp)

theorem full18_atoms (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, ∀ᶠ a in 𝓝[>] (1:ℝ), ∀ h ≥ ε, ∀ q : Fin n → ℝ,
      Orbit11Opt false a h q → ∀ i, exp (-D) ≤ q i := by
  have hs : IsCompact {q : Fin n → ℝ | Law q} := isCompact_stdSimplex (Fin n)
  have ht : IsCompact {q : Fin n → ℝ | Law q ∧ seed18Sum q ≤ -ε} :=
    hs.of_isClosed_subset (hs.isClosed.isClosed_le (grow18_continuous n).continuousOn
      continuousOn_const) (fun _ h => h.1)
  obtain ⟨D,hD⟩ := full18_interior ht (fun _ h => h.1)
    (fun _ h => grow18_positive h.1 (h.2.trans_lt (neg_neg_of_pos hε)))
  refine ⟨D,?_⟩
  filter_upwards [hD,self_mem_nhdsWithin] with a ha ha'
  intro u hu q ho
  have hh := grow18_renyi ho.1 ha'
  have hq : seed18Sum q ≤ -ε := by linarith only [hu,ho.2.1,hh]
  exact ha q ⟨ho.1,hq⟩ (by rw [ho.2.1]; exact ho)

end Selection
