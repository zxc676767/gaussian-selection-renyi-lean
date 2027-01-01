import Ties15Parallel

noncomputable section
open Set Filter Metric Complex
open scoped Topology
namespace Selection

structure Regular15 (U : Set Space15) (f : Space15 → ℂ) : Prop where
  cont : ContinuousOn f U
  lines : ∀ w, Along15 U w f

variable {U : Set Space15} {p v : Space15} {f g : Space15 → ℂ} {L : Form15}

theorem Regular15.div (hf : Regular15 U f) (ho : IsOpen U) (hv : L v = 1)
    (ht : ∀ p ∈ U, L p = 0 → f p = 0) :
    Regular15 U (Div15 L v f) := by
  have hc := div15_cont ho hv (hf.lines v) hf.cont ht
  refine ⟨hc,fun w => along15_center ?_⟩
  intro p hp
  have hmem : line15 p w ⁻¹' U ∈ 𝓝 (0:ℂ) :=
    (line15_pre ho p w).mem_nhds (by simpa only [mem_preimage,line15_zero] using hp)
  by_cases h : L p = 0
  · by_cases hw : L w = 0
    · exact div15_parallel ho hp hv hc (hf.lines w) h hw
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hmem,self_mem_nhdsWithin] with z hz hz'
      exact div15_away ho (hf.lines w) hz
        (by rw [line15_map,h,zero_add]; exact mul_ne_zero hz' hw)
    · have cl : Continuous (line15 p w) := continuous_const.add (continuous_id.smul continuous_const)
      exact (hc.continuousAt (ho.mem_nhds (show line15 p w 0 ∈ U by rwa [line15_zero]))).comp
        cl.continuousAt
  exact div15_away ho (hf.lines w) (by rwa [line15_zero]) (by rwa [line15_zero])

theorem Regular15.mul (hf : Regular15 U f) (hg : Regular15 U g) :
    Regular15 U (fun p => f p * g p) :=
  ⟨hf.cont.mul hg.cont,fun v p => (hf.lines v p).mul (hg.lines v p)⟩

theorem Regular15.sub (hf : Regular15 U f) (hg : Regular15 U g) :
    Regular15 U (fun p => f p - g p) :=
  ⟨hf.cont.sub hg.cont,fun v p => (hf.lines v p).sub (hg.lines v p)⟩

theorem regular15_form (L : Form15) (U : Set Space15) : Regular15 U L := by
  refine ⟨L.continuous.continuousOn,fun w p => ?_⟩
  simp_rw [line15_map]
  fun_prop

end Selection
