import Orbit12Transfer
import Jump18First

/-! Uniform winners and strict separation expressed in cut coordinates.
The vertical coordinate of each cut is the order, including the one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n k : ℕ} [NeZero n] {α w : ℝ}

theorem relay18_width (hk : 0 < k) (hn : k ≤ n) :
    0 ≤ orbit11UniformWidth k := by
  obtain ⟨hp,_,he,_⟩ := orbit12_uniform (by norm_num : (1:ℝ) < 2) hk hn
  exact (orbit12_nonneg hp).trans_eq he

theorem relay18_above (ha : 1 < α) (hk : 0 < k) (hn : k ≤ n)
    (hw : w ∈ Icc 0 (orbit11UniformWidth k)) :
    Orbit12Above n α w k ↔ α < orbit12Cut n k w := by
  rw [←not_le,←orbit12_cut_small hk hn hw ha]
  constructor
  · rintro h ⟨p,hp,hc⟩
    exact (h p hp).not_le hc
  intro h p hp
  exact lt_of_not_ge (fun hc => h ⟨p,hp,hc⟩)

theorem relay18_only (ha : 1 < α) (hk : 0 < k) (hn : k ≤ n) :
    Orbit12Only n α k ↔ orbit12Cut n k (orbit11UniformWidth k) < α := by
  letI : NeZero k := ⟨hk.ne'⟩
  have hw := relay18_width hk hn
  rw [←not_le,←orbit12_cut_big hk hn ⟨hw,le_rfl⟩ ha]
  constructor
  · rintro h ⟨p,hp,hc⟩
    exact (show k < (positiveSupport p).card from hc).ne (h.2 p hp).1.symm
  intro h
  apply orbit12_only_of_size ha hk hn
  intro p hp
  have hl := support_pos hp.1
  refine le_antisymm (le_of_not_gt fun hc => h ⟨p,hp,hc⟩) (le_of_not_gt ?_)
  intro hc
  have hu := orbit12_reach hl hp.1 le_rfl
  exact (orbit12_uniform_lt hl hc).not_le (hp.2.1.ge.trans hu)

end Selection
