import ZoneQTrim
import ZoneQPanel
import ZoneBernstein

/-! A finite quadrature certificate for each actual real moment. The
panel errors are summed with their lengths, so the estimate is uniform
over the number of panels and the choice of the lower cutoff. -/
noncomputable section
open MeasureTheory Set
namespace Selection

def zoneQRule (n : ℕ) (w x : ℕ → Fin 64 → ℝ) (f : ℝ → ℝ) :=
  ∑ i ∈ Finset.range n, ∑ j, w i j * f (x i j)

variable {r f : ℝ → ℝ} {s : Set ℝ} {n : ℕ} {z : ℕ → ℝ}
  {w x : ℕ → Fin 64 → ℝ}

theorem zoneQ_rule_bound (hf : Integrable f)
    (hp : ∀ i < n, ZoneQPanel (z i) (z (i+1)) (w i) (x i))
    (happ : ∀ i < n, ZoneQApprox f (z i) (z (i+1))) :
    |zoneQRule n w x f - (∫ t in (z 0)..(z n), f t)| ≤
      2 * (z n - z 0) * zoneQPanelTol := by
  have he := intervalIntegral.sum_integral_adjacent_intervals
    (a := z) (n := n) (fun _ _ => hf.intervalIntegrable)
  rw [zoneQRule,← he,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← Finset.sum_range_sub z n,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  exact zoneQ_panel_error hf (hp i (Finset.mem_range.mp hi)) (happ i (Finset.mem_range.mp hi))

theorem zoneQ_rule_error (hr : MomentZoneRate r) (hf : ZoneQDom r f) (hs : MeasurableSet s)
    (ha : -10 ≤ z 0) (hb : z n = 20) (he : s ∩ Ioc (-10) 20 = Ioc (z 0) 20)
    (hp : ∀ i < n, ZoneQPanel (z i) (z (i+1)) (w i) (x i))
    (happ : ∀ i < n, ZoneQApprox f (z i) (z (i+1))) :
    |zoneQRule n w x f - (∫ t in s, f t)| ≤ 1/10^50 := by
  have hpos : 0 ≤ z n-z 0 := by
    rw [← Finset.sum_range_sub z n]
    exact Finset.sum_nonneg fun i hi => sub_nonneg.mpr (hp i (Finset.mem_range.mp hi)).1.le
  have hmain := zoneQ_rule_bound hf.1 hp happ
  rw [intervalIntegral.integral_of_le (sub_nonneg.mp hpos),hb,← he] at hmain
  have hscale : 2*(20-z 0)*zoneQPanelTol ≤ 60*zoneQPanelTol :=
    mul_le_mul_of_nonneg_right (by linarith only [ha]) (by norm_num [zoneQPanelTol])
  apply (abs_sub_le _ (∫ t in s ∩ Ioc (-10:ℝ) 20, f t) _).trans
  exact (add_le_add (hmain.trans hscale) (zoneQ_trim hr hf hs).le).trans zone_gauss_scale.le

theorem zoneQ_clip_finite {a : ℝ} (ha : -10 ≤ a) :
    Ioi a ∩ Ioc (-10:ℝ) 20 = Ioc a 20 := by
  ext t
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ha.trans_lt h.1,h.2⟩⟩

theorem zoneQ_clip_zero (y : ℝ) :
    momentZoneCut 0 y ∩ Ioc (-10:ℝ) 20 = Ioc (-10:ℝ) 20 := by
  rw [momentZoneCut_zero,univ_inter]

theorem zoneQ_clip_mills {a : ℝ} (ha : -10 ≤ a) (y : ℝ) :
    momentZoneCut (millsL (a-y)) y ∩ Ioc (-10:ℝ) 20 = Ioc a 20 := by
  rw [momentZoneCut_mills,zoneQ_clip_finite ha]

end Selection
