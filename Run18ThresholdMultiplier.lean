import Run18ThresholdExp
import Run18WinningPower

/-! A single multiplier argument for both open bands and their right edges. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {ι : Type*} {F : Filter ι} {a y b d t : ι → ℝ} {A u L v : ℝ}

theorem threshold18_multiplier (ha : Tendsto a F (𝓝 A)) (hA : 0 < A)
    (hy : Tendsto y F (𝓝 u)) (hu : 0 < u)
    (hb : Tendsto b F (𝓝 0)) (hp : ∀ᶠ i in F, 0 < b i)
    (hs : Tendsto (fun i => (log (a i)-log (y i))/d i) F (𝓝 L)) (hl : 0 < L)
    (he : ∀ᶠ i in F, 0 < d i ∧ 0 < t i ∧ d i = t i*((a i)^(b i)-(y i)^(b i))) :
    Tendsto (fun i => b i*t i) F (𝓝 L⁻¹) := by
  have h1 := (winning18_head hy hu hb).mul hs
  have h2 := (winning18_head ha hA hb).mul hs
  rw [one_mul] at h1 h2
  have h := (ha.eventually (lt_mem_nhds hA)).and
    ((hy.eventually (lt_mem_nhds hu)).and (hp.and he))
  have hm := h.mono (fun i hi => threshold18_price hi.1 hi.2.1 hi.2.2.1
    hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2)
  have hh : Tendsto (fun i => 1/(b i*t i)) F (𝓝 L) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 (hm.mono fun _ H => H.1)
      (hm.mono fun _ H => H.2)
  simpa only [one_div,inv_inv] using hh.inv₀ hl.ne'

theorem threshold18_interior (ha : Tendsto a F (𝓝 A)) (hA : 0 < A)
    (hy : Tendsto y F (𝓝 u)) (hu : 0 < u)
    (hd : Tendsto d F (𝓝 v)) (hv : 0 < v) :
    Tendsto (fun i => (log (a i)-log (y i))/d i) F (𝓝 ((log A-log u)/v)) :=
  (((Real.continuousAt_log hA.ne').tendsto.comp ha).sub
    ((Real.continuousAt_log hu.ne').tendsto.comp hy)).div hd hv.ne'

end Selection
