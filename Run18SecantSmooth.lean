import Run18SecantBase

/-! A moving mean value theorem: convergence of derivatives on every path implies convergence of all secants shrinking to the same point. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {x y z t m D L δ ε : ℝ} {A B U V : ℝ → ℝ} {s : Set ℝ}
variable {ι : Type*} {F : Filter ι}

variable {f g j k : ι → ℝ} {P Q R : ι → ℝ → ℝ}

theorem sec18_smooth (hf : Tendsto f F (𝓝 m)) (hg : Tendsto g F (𝓝 m))
    (hh : ∀ᶠ i in F, f i < g i)
    (hd : ∀ᶠ i in F, ∀ t ∈ Icc (f i) (g i), HasDerivAt (Q i) (R i t) t)
    (ht : ∀ v : ι → ℝ, Tendsto v F (𝓝 m) → Tendsto (fun i => R i (v i)) F (𝓝 L)) :
    Tendsto (fun i => sec18S (Q i) (f i) (g i)) F (𝓝 L) := by
  let W i t := t ∈ Ioo (f i) (g i) ∧ sec18S (Q i) (f i) (g i) = R i t
  let v i := Classical.epsilon (W i)
  have he : ∀ᶠ i in F, W i (v i) := by
    filter_upwards [hh,hd] with i hi hb
    exact Classical.epsilon_spec (show ∃ t, W i t from sec18_mean hi hb)
  have hv : Tendsto v F (𝓝 m) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hg
      (he.mono fun _ h => h.1.1.le) (he.mono fun _ h => h.1.2.le)
  exact (ht v hv).congr' (he.mono fun _ h => h.2.symm)

end Selection
