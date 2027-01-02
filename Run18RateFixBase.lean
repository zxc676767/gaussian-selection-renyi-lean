import Run18RateScaleTransfer

/-! Closure of little-oh estimates on the displacement scale under scalar arithmetic and composition. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def RateFix18 (F : Filter ι) (b f : ι → ℝ) (x : ℝ) :=
  Tendsto f F (𝓝 x) ∧ Tendsto (fun i => (f i-x)/ratescale18R (b i)) F (𝓝 0)

theorem RateFix18.const (F : Filter ι) (b : ι → ℝ) (x : ℝ) :
    RateFix18 F b (fun _ => x) x := by
  exact ⟨tendsto_const_nhds,by simp only [sub_self,zero_div]; exact tendsto_const_nhds⟩

theorem RateFix18.congr (hf : RateFix18 F b f x) (he : f =ᶠ[F] g) :
    RateFix18 F b g x := by
  refine ⟨hf.1.congr' he,hf.2.congr' ?_⟩
  filter_upwards [he] with i hi
  rw [hi]

theorem RateFix18.comp {φ : ℝ → ℝ} (hf : RateFix18 F b f x) (hd : DifferentiableAt ℝ φ x) :
    RateFix18 F b (fun i => φ (f i)) (φ x) :=
  ⟨hd.continuousAt.tendsto.comp hf.1,ratescale18_comp_zero hd hf.1 hf.2⟩

theorem RateFix18.add (hf : RateFix18 F b f x) (hg : RateFix18 F b g y) :
    RateFix18 F b (fun i => f i+g i) (x+y) := by
  have hh := hf.2.add hg.2
  rw [zero_add] at hh
  refine ⟨hf.1.add hg.1,hh.congr' ?_⟩
  filter_upwards with i
  ring

theorem RateFix18.sub (hf : RateFix18 F b f x) (hg : RateFix18 F b g y) :
    RateFix18 F b (fun i => f i-g i) (x-y) := by
  have hh := hf.2.sub hg.2
  rw [sub_zero] at hh
  refine ⟨hf.1.sub hg.1,hh.congr' ?_⟩
  filter_upwards with i
  ring

theorem RateFix18.mul (hf : RateFix18 F b f x) (hg : RateFix18 F b g y) :
    RateFix18 F b (fun i => f i*g i) (x*y) := by
  have hh := (hf.2.mul hg.1).add (hg.2.const_mul x)
  rw [zero_mul,mul_zero,add_zero] at hh
  refine ⟨hf.1.mul hg.1,hh.congr' ?_⟩
  filter_upwards with i
  ring

end Selection
