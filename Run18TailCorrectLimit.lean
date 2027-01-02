import Run18TailCorrectAlgebra
import Run18TailCorrectPrice

/-! The entropy correction has a smaller explicit scale than
the limiting score. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

theorem tailcorr18_limit (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto (fun i => (1-P i (J i))/centerlaw18R (b i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i) :
    Tendsto (fun i => tailcorr18C (b i) (tailcharge18E (P i) (J i) (b i) (f i)) /
      (centerlaw18K (b i)*centerlaw18R (b i))) F
      (𝓝 (horizon18Z*m^2/centerlaw18L)) := by
  have ht := (tendsto_nhdsWithin_iff.mp hb).1.const_add 1
  rw [add_zero] at ht
  have hh := (((tailcorr18_price hb).mul (centerlaw18_center hb)).mul
    (tailcharge18_path hb hg hv)).div ht one_ne_zero
  rw [div_one,show 2/centerlaw18L*horizon18Z*(m^2/2) =
    horizon18Z*m^2/centerlaw18L by ring] at hh
  apply hh.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,
    (centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi hk
  exact (tailcorr18_identity hi hk _).symm

end Selection
