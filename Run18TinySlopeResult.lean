import Run18TinySlopeCenter

/-! Positivity of the centered quantile derivative and strict increase of the centered quantile gap on the whole right half-line. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tinyslope18_equiv (u x : ℝ) :
    0 < centererr18V u x ↔ u * centererr18R u < tinyslope18H u x := by
  rw [centererr18V,sub_pos,exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _),tinyslope18H]

theorem tinyslope18_result (hb : Tendsto b F (𝓝[>] 0)) :
    ∀ᶠ i in F, (∀ x ≥ centerlaw18K (b i), 0 < centererr18V (b i) x) ∧
      StrictMonoOn (centererr18D (b i)) (Ici (centerlaw18K (b i))) := by
  filter_upwards [tinyslope18_mono hb,tinyslope18_center hb,
    (centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hm hd hk
  have he (x : ℝ) (hx : centerlaw18K (b i) ≤ x) : 0 < centererr18V (b i) x :=
    (tinyslope18_equiv _ _).mpr (((tinyslope18_equiv _ _).mp hd).trans_le
      (hm.monotoneOn (mem_Ici.mpr le_rfl) hx hx))
  refine ⟨he,?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun _ hx => (centererr18_d _ (hk.trans_le hx)).continuousAt.continuousWithinAt
  intro x hx
  rw [interior_Ici,mem_Ioi] at hx
  rw [(centererr18_d _ (hk.trans hx)).deriv]
  exact he x hx.le

end Selection
