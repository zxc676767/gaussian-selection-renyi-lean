import Run18OrderSidesWindow
import Run18OrderAreaZero

/-! Almost-everywhere winners on a nonempty interval must agree with the adjacent label on the side meeting its endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b s t δ : ℝ} {i j r : ℕ} {right : Bool}
variable [NeZero n]

omit [NeZero n] in
theorem ordersides18_pick {P : ℝ → Prop} (ha : x < y) (hl : a ≤ x) (hr : y ≤ b)
    (hp : ∀ᵐ s ∂(volume.restrict (Ioo a b)), P s) : ∃ t ∈ Ioo x y, P t := by
  have hv : volume (Ioo x y) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)).ne'
  exact Measure.exists_mem_of_measure_ne_zero_of_ae hv
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hl hr) hp)

theorem ordersides18_force (hb : 0 < b) (hx : 0 ≤ x) (hy : y ≤ log n)
    (hu : h ∈ Ioo x y) (hl : orderarea18I n i b x h = 0)
    (hr : orderarea18I n j b h y = 0) :
    i = twinjump18J false n (1+b) h ∧ j = twinjump18J true n (1+b) h := by
  have hh : h ∈ Ioo 0 (log n) := ⟨hx.trans_lt hu.1,hu.2.trans_le hy⟩
  obtain ⟨δ,hd,_,_,hp,hq⟩ := ordersides18_window (lt_add_of_pos_right 1 hb) hh
  obtain ⟨s,hs,hsi⟩ := ordersides18_pick (max_lt hu.1 (sub_lt_self h hd))
    (le_max_left _ _) le_rfl ((orderarea18_zero hb hx hh.2.le i).mp hl)
  obtain ⟨t,ht,htj⟩ := ordersides18_pick (lt_min hu.2 (lt_add_of_pos_right h hd))
    le_rfl (min_le_left _ _) ((orderarea18_zero hb hh.1.le hy j).mp hr)
  rw [hp s ⟨(max_lt_iff.mp hs.1).2,hs.2⟩,mem_singleton_iff] at hsi
  rw [hq t ⟨ht.1,(lt_min_iff.mp ht.2).2⟩,mem_singleton_iff] at htj
  exact ⟨hsi,htj⟩

end Selection
