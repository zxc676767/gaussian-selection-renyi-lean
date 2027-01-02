import Run18RecoverTailSlice

/-! Every law of entropy below log two with its largest entry first
has one and only one conditional parameter. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {q : Fin n → ℝ} {a h x y w m : ℝ}

variable {p : Fin (n+1) → ℝ}

def recovertail18Chart (a h : ℝ) (q : Fin n → ℝ) :=
  recovertail18P q (recovertail18X a h q)

theorem recovertail18_valid (hq : Law q) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2)) :
    Law (recovertail18Chart a h q) ∧ entropy a (recovertail18Chart a h q) = h ∧
      ∀ k, recovertail18Chart a h q k ≤ recovertail18Chart a h q 0 := by
  obtain ⟨hx,he⟩ := recovertail18_spec hq ha hh
  have hc := Ioo_subset_Icc_self hx
  exact ⟨recovertail18_law hq hc,he,recovertail18_leader hq hc⟩

theorem recovertail18_index (hq : Law q) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2)) :
    recovertail18Q (recovertail18Chart a h q) = q :=
  recovertail18_encode q (recovertail18_spec hq ha hh).1.1

theorem recovertail18_complete (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2)) :
    (Law p ∧ entropy a p = h ∧ ∀ k, p k ≤ p 0) ↔
      ∃! q, Law q ∧ recovertail18Chart a h q = p := by
  constructor
  · rintro ⟨hp,he,hj⟩
    have hx := recovertail18_half hp ha he hh hj
    have hq := recovertail18_conditional hp hx.1
    have hr := recovertail18_decode hx.1
    have hs := (recovertail18_unique hq ha hh).unique (recovertail18_spec hq ha hh)
      ⟨hx,by rwa [hr]⟩
    refine ⟨recovertail18Q p,⟨hq,?_⟩,?_⟩
    · rwa [recovertail18Chart,hs]
    rintro q ⟨hl,ht⟩
    rw [← ht,recovertail18_index hl ha hh]
  rintro ⟨q,⟨hq,rfl⟩,_⟩
  exact recovertail18_valid hq ha hh

end Selection
