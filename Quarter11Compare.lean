import ZoneAll
import GridFixed

noncomputable section
open Real MeasureTheory Set Filter
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {r : ℝ → ℝ}

theorem quarter11_ratio (hr : MomentZoneRate r) {z : ℝ}
    (henv : ∀ t, r t * gaussianOmega t ≤
      deriv (fun x => log (gaussianK p v (z+x))) t) :
    Monotone (fun t => gaussianK p v (z+t) / momentZoneG r t) := by
  let f := fun t => gaussianReverseSum p v (z+t) - r t * gaussianOmega t
  have hf (t : ℝ) : 0 ≤ f t := by
    have h := henv t
    rw [(tilt_shift_log p v z t).deriv] at h
    exact sub_nonneg.mpr h
  have he (a : ℝ) : log (gaussianK p v (z+a) / momentZoneG r a) =
      -(∫ t in Ioi a, f t) := by
    obtain ⟨hi,he⟩ := momentZone_log_tail p v z a
    unfold f
    rw [log_div (long_K_pos p v _).ne' (momentZoneG_pos r _).ne',
      integral_sub hi (momentZoneRate_int hr a),he,momentZoneG,log_exp]
    ring
  intro a b hab
  apply (log_le_log_iff (div_pos (long_K_pos _ _ _) (momentZoneG_pos _ _))
    (div_pos (long_K_pos _ _ _) (momentZoneG_pos _ _))).mp
  rw [he,he]
  have hi : IntegrableOn f (Ioi a) :=
    (momentZone_log_tail p v z a).1.sub (momentZoneRate_int hr a)
  exact neg_le_neg (setIntegral_mono_set hi (ae_of_all _ hf)
    (ae_of_all _ (fun _ h => Ioi_subset_Ioi hab h)))

theorem quarter11_gaussian (hp : Law p) {r : ℝ → ℝ} (hr : MomentZoneRate r)
    {z : ℝ} (henv : ∀ t, r t * gaussianOmega t ≤
      deriv (fun x => log (gaussianK p v (z+x))) t)
    (hu : 0 ≤ u) (y : ℝ) :
    let J := fun t => gaussianJ p v (z+t)
    momentZoneR (momentZoneG r) u y * (deriv J y - u*J y) ≤
      momentZoneD (momentZoneG r) u y * (deriv (deriv J) y - momentZoneQ u * J y) := by
  have hc : Continuous (gaussianK p v) :=
    continuous_iff_continuousAt.mpr fun s => (fisher_K_deriv p v s).continuousAt
  have hk : MomentZoneKernel (fun t => gaussianK p v (z+t)) := by
    refine ⟨hc.measurable.comp (measurable_const.add measurable_id),fun _ => long_K_pos _ _ _,?_⟩
    intro s
    apply Integrable.of_integral_ne_zero
    change momentZoneJ (fun t => gaussianK p v (z+t)) s ≠ 0
    rw [momentZone_translate]
    exact (gaussianJ_pos hp v _).ne'
  have h := momentZone_support hk (momentZoneG_kernel hr) (quarter11_ratio hr henv) hu y
  rwa [momentZone_translate] at h

end Selection
