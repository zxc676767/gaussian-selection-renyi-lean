import Run18FloorDerivative

noncomputable section
open Real Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {b t s : ι → ℝ} {x y : ℝ}

theorem floor18_mesh_limit (hb : Tendsto b l (𝓝 0)) :
    Tendsto (fun i => 2*b i*log 2) l (𝓝 0) := by
  simpa only [mul_zero,zero_mul] using (hb.const_mul 2).mul_const (log 2)

theorem floor18_a_limit (ht : Tendsto t l (𝓝 x)) :
    Tendsto (fun i => floor18A (t i)) l (𝓝 (floor18A x)) :=
  (floor18_a_d x).continuousAt.tendsto.comp ht

theorem floor18_f_limit (hy : 0 < y) (hs : Tendsto s l (𝓝 y)) :
    Tendsto (fun i => floor18F (s i)) l (𝓝 (floor18F y)) :=
  (floor18_f_d hy).continuousAt.tendsto.comp hs

theorem floor18_small (hb : Tendsto b l (𝓝 0)) (c : ℝ) :
    Tendsto (fun i => c * √(b i)) l (𝓝 0) := by
  simpa only [sqrt_zero,mul_zero] using hb.sqrt.const_mul c

theorem floor18_coeff (hb : Tendsto b l (𝓝 0)) (ht : Tendsto t l (𝓝 x)) :
    Tendsto (fun i => floor18A (t i) - b i*log 2) l (𝓝 (floor18A x)) := by
  simpa only [zero_mul,sub_zero] using (floor18_a_limit ht).sub (hb.mul_const (log 2))

theorem floor18_strict {f g u : ι → ℝ} (hf : Tendsto f l (𝓝 x))
    (hg : Tendsto g l (𝓝 (x*y))) (hx : 0 < x)
    (hu : ∀ᶠ i in l, f i*u i ≤ g i) :
    ∀ w > y, ∀ᶠ i in l, u i < w := by
  intro w hw
  have h := hg.div hf hx.ne'
  rw [mul_div_cancel_left₀ _ hx.ne'] at h
  filter_upwards [hu,hf.eventually (lt_mem_nhds hx),
    h.eventually (gt_mem_nhds hw)] with i hi hf' hi'
  exact lt_of_le_of_lt ((le_div_iff₀ hf').mpr ((mul_comm _ _).trans_le hi)) hi'

end Selection
