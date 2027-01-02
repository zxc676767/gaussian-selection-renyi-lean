import Run18MassBridgeChoice

/-! Each feasible row is independent of the padding dimension. A support wins exactly when one of its rows has the global minimum cost. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {r j i : ℕ} {c v : ℝ} {right : Bool}

def MassBlock18Full (n : ℕ) (α h : ℝ) (j : ℕ) (c : ℝ) :=
  ∃ t m, MassList18Valid n h t m ∧ j = m+1 ∧ c = masslist18C t m α h

theorem massblock18_transfer (hv : MassBlock18Full n α h j c) (hj : j ≤ k) :
    MassBlock18Full k α h j c := by
  obtain ⟨t,m,⟨hm,_,hu,hl⟩,rfl,rfl⟩ := hv
  exact ⟨t,m,⟨hm,hj,hu,hl⟩,rfl,rfl⟩

variable [NeZero n]

theorem massblock18_le (ha : 1 < α) (hv : MassBlock18Full n α h j c) :
    orbit11Answer false n α h ≤ c := by
  obtain ⟨t,m,ht,_,rfl⟩ := hv
  obtain ⟨hp,he,hw,_⟩ := massbridge18_feasible ha ht
  exact (orbit11_min_bound ha hp he).trans_eq hw

theorem massblock18_exact (ha : 1 < α) (hh : 0 < h) :
    j ∈ Orbit11Supports false n α h ↔
      MassBlock18Full n α h j (orbit11Answer false n α h) := by
  rw [orbit11_supports_iff ha]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨t,m,hw,σ,he⟩ := massbridge18_cover ha hh hp
    have hf := massbridge18_feasible ha hw.1
    refine ⟨t,m,hw.1,?_,?_⟩
    · rw [he,orbit11_support_perm,hf.2.2.2.2]
    rw [orbit11_min_answer ha hp.1 hp.2.1 hp.2.2,he,gaussianWidth_perm,hf.2.2.1]
  rintro ⟨t,m,ht,rfl,hc⟩
  obtain ⟨hp,he,hw,_,hs⟩ := massbridge18_feasible ha ht
  exact ⟨_,⟨hp,he,(orbit11_min_test ha hp he).mpr (hw.trans hc.symm)⟩,hs⟩

end Selection
