import Run18RateCostBase

/-! At the cutoff u squared, even the leading profile is negligible compared with the first correction. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem rateend18_mono : MonotoneOn shiftpair18F (Ici (0:ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact shiftpair18_continuous.continuousOn
  · rw [interior_Ici]
    exact fun _ hx => (shiftpair18_deriv hx).differentiableAt.differentiableWithinAt
  rw [interior_Ici]
  intro x hx
  rw [(shiftpair18_deriv hx).deriv]
  exact sq_nonneg _

theorem rateend18_cut (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => shiftpair18F ((b i)^2) / ratescale18R (b i)) F (𝓝 0) := by
  have hi := ratescale18_inv hb
  have ht := (tendsto_nhdsWithin_iff.mp hb).1.mul
    (((hi.const_add 2).pow 2).add (hi.pow 2))
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,
    (ratescale18_top hb).eventually (eventually_gt_atTop 0)] with i hi hl
  have hp : 0 < b i := hi
  have he : log (b i) = -ratescale18L (b i) := by rw [ratescale18L,one_div,log_inv,neg_neg]
  rw [shiftpair18F,log_pow,Nat.cast_ofNat,he,ratescale18R]
  field_simp
  ring

end Selection
