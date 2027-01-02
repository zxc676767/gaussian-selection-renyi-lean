import Run18MassBlockSmall

/-! The exact support test allows any smaller dimension as the initial problem and retains every tie across the cut. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {r j i : ℕ} {c v : ℝ} {right : Bool}

variable [NeZero n] [NeZero k]

theorem massblock18_keep (ha : 1 < α) (hh : 0 < h) (hk : k ≤ n)
    (hj : j ∈ Orbit11Supports false n α h) :
    MassBlock18List n k α h j (orbit11Answer false n α h) := by
  have hf := (massblock18_exact ha hh).mp hj
  rcases le_or_gt j k with hl|hl
  · have hg := massblock18_transfer hf hl
    have hs := (massblock18_slot hh hg).1.trans hl
    have he := le_antisymm (massblock18_pad ha hh hk hs) (massblock18_le ha hg)
    exact Or.inl ⟨hs,(massblock18_exact ha hh).mpr (he ▸ hg),he⟩
  exact Or.inr ⟨hl,hf⟩

theorem massblock18_result (ha : 1 < α) (hh : h ∈ Ioc 0 (log n)) (hk : k ≤ n) :
    MassBlock18Win n k α h j ↔ j ∈ Orbit11Supports false n α h := by
  constructor
  · rintro ⟨c,hc,hl⟩
    have hs : ⌈exp h⌉₊ ≤ n := Nat.ceil_le.mpr ((le_log_iff_exp_le (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)) : 0 < (n:ℝ))).mp hh.2)
    obtain ⟨i,hi⟩ := massblock18_exists ha hh.1 hs
    have hf := massblock18_in ha hh.1 hk hc
    have he := le_antisymm (hl i _ (massblock18_keep ha hh.1 hk hi)) (massblock18_le ha hf)
    exact (massblock18_exact ha hh.1).mpr (he ▸ hf)
  intro hj
  exact ⟨_,massblock18_keep ha hh.1 hk hj,fun _ _ hv =>
    massblock18_le ha (massblock18_in ha hh.1 hk hv)⟩

end Selection
