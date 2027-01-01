import Run18RelayCross

/-! If a reversal appears after several labels have been added, then
it was already present, or it is witnessed at a newly available cut.
This implication does not require any shape assumption. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n d k : ℕ} [NeZero n] [NeZero d] {α : ℝ} {s : Bool}

theorem relay18_split (hk : 0 < k) (hkd : k ≤ d) (hd : d ≤ n)
    (h : Relay18Cross s n k α) :
    Relay18Cross s d k α ∨ Relay18Cross s n d α := by
  obtain ⟨u,v,hp,hq,hr,hx,hy⟩ := h
  have hv : v ∈ Icc 0 (orbit11UniformWidth k) := ⟨hp.trans hq.le,hr⟩
  have hu : u ∈ Icc 0 (orbit11UniformWidth k) := ⟨hp,hq.le.trans hr⟩
  have ht := orbit12_width_bound hk hkd hv
  rw [orbit12_top_uniform] at ht
  rw [orbit12_update hk hkd hd hu] at hx
  rw [orbit12_update hk hkd hd hv] at hy
  rcases le_total (orbit12Cut d k u) (orbit12Cut n d u) with he|he
  · rw [max_eq_right he] at hx
    exact Or.inr ⟨u,v,hp,hq,ht.2,hx,hy.left (le_max_right _ _)⟩
  rw [max_eq_left he] at hx
  exact Or.inl ⟨u,v,hp,hq,hr,hx,hy.left (le_max_left _ _)⟩

theorem relay18_reduce (ha : 1 < α) (hd : d < n)
    (h : Jump18Reversal s n α) :
    Jump18Reversal s d α ∨ ∃ k, d ≤ k ∧ k < n ∧ Relay18Cross s n k α := by
  obtain ⟨j,hj,hjn,hc⟩ := (relay18_cross s ha).mp h
  rcases lt_or_ge j d with he|he
  · rcases relay18_split (by omega : 0 < j) he.le hd.le hc with h1|h1
    · exact Or.inl ((relay18_cross s ha).mpr ⟨j,hj,he,h1⟩)
    exact Or.inr ⟨d,le_rfl,hd,h1⟩
  exact Or.inr ⟨j,he,hjn,hc⟩

omit [NeZero d] in
theorem relay18_last (ha : 1 < α)
    (h : Jump18Reversal s (n+1) α) :
    Jump18Reversal s n α ∨ Relay18Cross s (n+1) n α := by
  rcases relay18_reduce ha (Nat.lt_succ_self n) h with he|⟨k,hk,hk',he⟩
  · exact Or.inl he
  rw [show k=n by omega] at he
  exact Or.inr he

end Selection
