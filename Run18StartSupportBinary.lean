import Run18LowEndsResult
import List12Support

/-! The binary optimizing orbit forces the support set to be the singleton two and every larger feasible row to have strictly higher cost. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable [NeZero n] {r : ℕ}

theorem startsupport18_binary (ha : 1 < α) (hh : h ∈ Icc (0:ℝ) (log n))
    (hb : LowEnds18Minimum n α h) :
    Orbit11Supports false n α h = {2} := by
  have he (p : Fin n → ℝ) (hp : Orbit11Opt false α h p) :
      (positiveSupport p).card = 2 := by
    obtain ⟨x,y,ht⟩ := ((hb.2.2 p).mp hp).2.2
    exact ht.support_card
  ext r
  rw [orbit11_supports_iff ha,mem_singleton_iff]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact he p hp
  rintro rfl
  obtain ⟨p,hp⟩ := orbit12_achieved (n := n) false ha hh
  exact ⟨p,hp,he p hp⟩

theorem startsupport18_strict (ha : 1 < α) (hh : 0 < h)
    (hs : Orbit11Supports false n α h = {2}) (hr : 2 < r) (hn : r ≤ n) :
    list12Cost α h 2 < list12Cost α h r := by
  have h₂ := (list12_support ha hh).mp (show 2 ∈ Orbit11Supports false n α h by simp [hs])
  have he := h₂.1.trans hr.le
  refine (h₂.2.2 r he hn).lt_of_ne ?_
  intro e
  have ht : r ∈ Orbit11Supports false n α h := (list12_support ha hh).mpr
    ⟨he,hn,fun s hl hu => e.symm.trans_le (h₂.2.2 s hl hu)⟩
  rw [hs,mem_singleton_iff] at ht
  exact hr.ne' ht

end Selection
