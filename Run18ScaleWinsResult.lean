import Run18ScaleWinsValue

/-! Both labelled extremizer sets from the signed radial integral and the phase table, including ties and all endpoint entropies. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

open Classical in
def scalewins18Win (upper : Bool) (n : ℕ) (α h : ℝ) : Finset (Orbit11Index n) :=
  let C := scaletable18Index upper n α h
  let f := scalewins18Value (n := n) α h
  C.filter fun I => if upper then ∀ J ∈ C, f J ≤ f I
                    else ∀ J ∈ C, f I ≤ f J

theorem scalewins18_win (ha : 1 < α) :
    scalewins18Win upper n α h = phaseall18Win upper n α h := by
  classical
  ext I
  simp only [scalewins18Win,phaseall18Win,← scaletable18_index ha,Finset.mem_filter]
  refine and_congr_right fun hI => ?_
  rw [(scalewins18_value ha I hI).2]
  split
  · exact forall_congr' fun J => forall_congr' fun hJ => by rw [(scalewins18_value ha J hJ).2]
  exact forall_congr' fun J => forall_congr' fun hJ => by rw [(scalewins18_value ha J hJ).2]

open Classical in
def scalewins18Laws (upper : Bool) (n : ℕ) (α h : ℝ) : Finset (Fin n → ℝ) :=
  (scalewins18Win upper n α h).biUnion fun I =>
    (Finset.univ : Finset (Equiv.Perm (Fin n))).image fun σ : Equiv.Perm (Fin n) =>
      scalewins18Point α h I ∘ σ

theorem scalewins18_laws (ha : 1 < α) :
    scalewins18Laws upper n α h = phaseall18Laws upper n α h := by
  classical
  rw [scalewins18Laws,phaseall18Laws,← scalewins18_win ha]
  refine Finset.biUnion_congr rfl ?_
  intro I hI
  simp only [scalewins18Win,Finset.mem_filter] at hI
  rw [(scalewins18_value ha I hI.1).1]

theorem scalewins18_result [NeZero n] {p : Fin n → ℝ} (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    p ∈ scalewins18Laws upper n α h ↔ Orbit11Opt upper α h p := by
  rw [scalewins18_laws ha]
  exact phaseall18_result ha hh

end Selection
