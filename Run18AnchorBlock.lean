import Run18AnchorStart

/-! Eliminate the order quantifier from the strict peak test.
The tie between an old terminal height and a new peak has to be
distinguished from equality of all three heights. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def Anchor18Block (n : ℕ) : Prop :=
  n = 2 ∨ 1+envelope18Peak n < relay18End (n-1) ∨
    1+envelope18Peak n = relay18End (n-1) ∧ relay18End n < 1+envelope18Peak n

variable {n : ℕ} {c : ℝ}

theorem anchor18_heights (hn : 2 ≤ n) :
    1 < 1+envelope18Peak n ∧ relay18End n ≤ 1+envelope18Peak n := by
  obtain ⟨_,_,_,h⟩ := envelope18_peak hn
  exact ⟨lt_add_of_pos_right 1 (envelope18_positive hn),
    h _ ⟨relay18_width (by omega : 0 < n) (Nat.le_succ n),le_rfl⟩⟩

theorem anchor18_block (hn : 2 ≤ n) :
    (∀ a ∈ Ioo 1 c, Anchor18Test n a) ↔
    (Anchor18Block n → c ≤ 1+envelope18Peak n) := by
  obtain ⟨hp,he⟩ := anchor18_heights hn
  constructor
  · intro h hb
    by_contra! hc
    rcases hb with h₂|hl|⟨hx,hx'⟩
    · obtain ⟨a,ha,hu⟩ := exists_between hc
      exact ha.asymm (h a ⟨hp.trans ha,hu⟩ ⟨he.trans_lt ha,Or.inl h₂⟩)
    · obtain ⟨a,ha,hu⟩ := exists_between (lt_min hc hl)
      obtain ⟨hv,hw⟩ := lt_min_iff.mp hu
      exact ha.asymm (h a ⟨hp.trans ha,hv⟩ ⟨he.trans_lt ha,Or.inr hw.le⟩)
    exact (lt_irrefl _) (h _ ⟨hp,hc⟩ ⟨hx',Or.inr hx.le⟩)
  rintro h a ha ⟨hx,hx'⟩
  by_contra! hm
  apply ha.2.not_le
  refine le_trans (h ?_) hm
  rcases hx' with h₂|hl
  · exact Or.inl h₂
  rcases (hm.trans hl).eq_or_lt with heq|hlt
  · exact Or.inr (Or.inr ⟨heq,hx.trans_le (hl.trans_eq heq.symm)⟩)
  exact Or.inr (Or.inl hlt)

end Selection
