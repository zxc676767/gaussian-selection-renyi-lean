import Run18PhaseInverseLocal

/-! The reciprocal logarithmic derivative extends continuously with value zero at the singular endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F G W g : ℝ → ℝ} {a b x z : ℝ} {upper : Bool}
open MeasureTheory

theorem phaseinverse18_bound (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hh : h ≤ log ↑(k+l : ℕ))
    (hx : x ∈ Ioo 0 (phaselow18Cut α (k+l+m))) :
    let F := phasechart18F k l m α h
    let Z := phaseremove18Z F
    Tendsto Z (𝓝[>] 0) (𝓝 0) ∧
    ContinuousOn (phasevar18Left Z 0) (Icc 0 x) ∧
    (IntervalIntegrable (phasearc18R F) volume 0 x ↔
      IntervalIntegrable (deriv Z) volume 0 x) := by
  intro F Z
  have hd := phaselimit18_diverge ha hk hl hm lo hi hh (G:=F) (fun _ _ => rfl)
  have ht : Tendsto Z (𝓝[>] 0) (𝓝 0) := by
    apply (tendsto_inv_atTop_zero.comp hd).congr'
    filter_upwards with t
    exact inv_div _ _
  have hm' (t : ℝ) (hy : t ∈ Ioc (0:ℝ) x) :=
    phaseinverse18_pos ha hk hl hm lo hi hh (u:=t) ⟨hy.1,hy.2.trans_lt hx.2⟩
  have hc := phasevar18_left ht (a:=x) (fun t h => (hm' t h).2.2.1.continuousAt)
  have hx' : x < 1/8 := (lt_min_iff.mp hx.2).1
  refine ⟨ht,hc,phaseinverse18_local hx.1 ?_ ?_ ?_ hc⟩
  · exact fun t h' => phasechart18_interior ha hk hl hm lo hi t
      ⟨h'.1,h'.2.trans (by linarith only [hx'])⟩
  · exact fun t h' => (hm' t ⟨h'.1,h'.2.le⟩).2.1
  exact fun _ h' => (phasevar18_germ Z 0 h'.1).eq_of_nhds

end Selection
