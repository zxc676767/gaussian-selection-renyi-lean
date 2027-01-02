import Run18ThresholdSecant

/-! The logarithmic decay constant on every open entropy band. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {j n : ℕ} [NeZero n] {p : ℝ → Fin n → ℝ}
  {a y z : ℝ → ℝ} {h u v : ℝ}

theorem threshold18_open (hj : 0 < j) (hn : j+1 < n)
    (hh : h ∈ Ioc (log j) (log ((j:ℝ)+1)))
    (hu : u ∈ Ioo 0 (continuity18R j)) (hu' : continuity18B j u = h)
    (hv : 0 < v) (hv' : threshold18W j v = u)
    (ho : ∀ᶠ s in 𝓝[>] (1:ℝ), Orbit11Opt true s h (p s) ∧
      Orbit11Levels (p s) j 1 (n-j-1) (a s) (y s) (z s)) :
    Tendsto (fun s => (s-1)^2*log (z s)) (𝓝[>] 1)
      (𝓝 (-(winning18C ((j:ℝ)+1))*(v/log (continuity18A j u/u))^2)) := by
  obtain ⟨d,x,t,he⟩ := threshold18_lift ho
  have hu0 := Ioo_subset_Ioc_self hu
  have hd := (threshold18_gaps hj hn hh hu0 hu' hv' ho he).2
  have hc := continuity18_limit hj hn hh hu0 hu' ho
  have ha : Tendsto a (𝓝[>] 1) (𝓝 (continuity18A j u)) := (continuous_fst.tendsto _).comp hc
  have hy : Tendsto y (𝓝[>] 1) (𝓝 u) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hc
  have hA := threshold18_A_pos hj hu0
  have hl := threshold18_interior ha hA hy hu.1 hd hv
  have hL := div_pos (sub_pos.mpr (Real.log_lt_log hu.1 (continuity18_head hj hu.2))) hv
  have hp := (threshold18_secant hj hn hh hu0 hu' ho he hd hL hl).2
  rw [inv_div] at hp
  rwa [Real.log_div hA.ne' hu.1.ne']

theorem threshold18_band (hj : 0 < j) (hn : j+1 < n)
    (hh : h ∈ Ioo (log j) (log ((j:ℝ)+1))) :
    ∃ u v, u ∈ Ioo 0 (continuity18R j) ∧ continuity18B j u = h ∧
      0 < v ∧ threshold18W j v = u ∧
      ∀ (p : ℝ → Fin n → ℝ) (a y z : ℝ → ℝ),
        (∀ᶠ s in 𝓝[>] (1:ℝ), Orbit11Opt true s h (p s) ∧
          Orbit11Levels (p s) j 1 (n-j-1) (a s) (y s) (z s)) →
        Tendsto (fun s => (s-1)^2*log (z s)) (𝓝[>] 1)
          (𝓝 (-(winning18C ((j:ℝ)+1))*(v/log (continuity18A j u/u))^2)) := by
  have hh0 := Ioo_subset_Ioc_self hh
  obtain ⟨u,⟨hu,he⟩,_⟩ := continuity18_root hj hh0
  obtain ⟨v,⟨hv,hv'⟩,_⟩ := threshold18_root hj hu
  have hu' : u ≠ continuity18R j := by
    intro h
    rw [h,(continuity18_edge hj).2] at he
    exact hh.2.ne he.symm
  have hv0 := hv.lt_of_ne (Ne.symm (mt (threshold18_zero_iff hj hv').mp hu'))
  have hu0 : u ∈ Ioo 0 (continuity18R j) := ⟨hu.1,hu.2.lt_of_ne hu'⟩
  exact ⟨u,v,hu0,he,hv0,hv',fun _ _ _ _ ho => threshold18_open hj hn hh0 hu0 he hv0 hv' ho⟩

end Selection
