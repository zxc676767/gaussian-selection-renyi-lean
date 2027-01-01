import Run18AnchorRun

/-! Local tests for the single-level rule at a fixed order.
No monotonicity of the terminal heights in the dimension is assumed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def Anchor18Check (n : ℕ) (a : ℝ) : Prop :=
  (a < relay18End n → ¬ Jump18Reversal false (n+1) a) ∧
  (a = relay18End n → Jump18Reversal false (n+1) a) ∧
  (a ≤ relay18End n → ¬ Jump18Reversal true (n+1) a) ∧
  Anchor18Test n a

variable {n : ℕ} {b : ℝ}

theorem anchor18_prefix (hb : 0 < b) :
    (∀ i ∈ Icc 2 n, Terminal18Good i b) ↔
    (∀ i ∈ Icc 2 n, Anchor18Check i (1+b)) := by
  constructor
  · intro h i hi
    obtain ⟨ho,hf⟩ := (anchor18_rule hb hi.1).mp (h i hi)
    exact ⟨fun hl hr => hl.not_le (ho.mp hr),
      fun he => ho.mpr he.ge,fun hs hr => (hf.mp hr).not_le hs,
      anchor18_need hb hi.1 (fun j hj => h j ⟨hj.1,hj.2.trans hi.2⟩)⟩
  intro h i hi
  apply (anchor18_rule hb hi.1).mpr
  have ha : 1 < 1+b := by linarith only [hb]
  obtain ⟨hl,he,hf,_⟩ := h i hi
  rcases lt_or_ge (relay18End i) (1+b) with hp|hp
  · obtain ⟨_,hm⟩ := anchor18_run ha hi.1
      (fun j hj => (h j ⟨hj.1,hj.2.trans hi.2⟩).2.2.2) hp
    exact ⟨iff_of_true (hm.jump ha false) hp.le,iff_of_true (hm.jump ha true) hp⟩
  refine ⟨?_,iff_of_false (hf hp) (not_lt.mpr hp)⟩
  rcases hp.eq_or_lt with hx|hx
  · exact iff_of_true (he hx) hx.ge
  exact iff_of_false (hl hx) hx.not_le

theorem anchor18_witness (hb : 0 < b) (hn : 2 ≤ n)
    (h : ∀ i ∈ Icc 2 n, Terminal18Good i b)
    (hr : Jump18Reversal true (n+1) (1+b)) :
    ∃ k, Relay18Mark (n+1) (1+b) k := by
  have he := ((anchor18_rule hb hn).mp (h n ⟨hn,le_rfl⟩)).2.mp hr
  exact anchor18_run (by linarith only [hb]) hn
    (fun i hi => ((anchor18_prefix hb).mp h i hi).2.2.2) he

end Selection
