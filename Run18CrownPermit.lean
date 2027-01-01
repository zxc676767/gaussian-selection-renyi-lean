import Run18CrownTail
import Run18BulkTest

/-! The scalar criterion is met for every sufficiently large
scale whenever L exceeds the binary constant. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {L D : ℝ}

theorem crown18_product (L : ℝ) :
    Tendsto (fun k : ℝ => (crown18A L k-1)*k) atTop (𝓝 L) := by
  apply (tendsto_const_nhds (x := L)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  rw [crown18A,add_sub_cancel_left,div_mul_cancel₀ _ hk.ne']

theorem crown18_permit (hl : bin18Lambda < L) (R δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ k : ℝ in atTop, ∀ T ≤ crown18E L δ k,
      Bulk18Test k (crown18A L k) R T δ (barrier18Z k) := by
  have hk : Tendsto (fun k : ℝ => k) atTop atTop := tendsto_id
  have ha : Tendsto (crown18A L) atTop (𝓝 1) := by
    simpa only [crown18A,add_zero] using (crown18_small L).const_add 1
  have hR : Tendsto (fun k => (crown18A L k-1)*R) atTop (𝓝 0) := by
    simpa only [sub_self,zero_mul] using (ha.sub_const 1).mul_const R
  have hc := group18_factor (R := fun _ => R) hk ha (crown18_product L) hR
  have hT := crown18_decay (bin18_lambda.trans hl) δ
  have hx := group18_separate (R := fun _ => R) hk ha (crown18_product L) hl hR hT hd
  filter_upwards [group18_eventually,hc.eventually (lt_mem_nhds hl),hx] with k hu hv hw
  intro T h
  exact ⟨barrier18_z_pos k,hu.le,sub_nonneg.mpr hv.le,hw δ T le_rfl h⟩

end Selection
