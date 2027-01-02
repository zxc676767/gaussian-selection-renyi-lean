import Run18PivotFormResult

/-! A pair of bounds on the positive index. One map witnesses a positive subspace and the kernel of the second is nonpositive. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {B : PivotForm18 n} {v : Fin n → ℝ}

def PivotCert18 (B : PivotForm18 n) (r : ℕ) : Prop :=
  (∃ F : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ), ∀ w, w ≠ 0 → 0 < B (F w) (F w)) ∧
  (∃ E : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ), ∀ x, E x = 0 → B x x ≤ 0)

theorem pivotcert18_zero (hz : ∀ x y, B x y = 0) : PivotCert18 B 0 := by
  refine ⟨⟨0,fun w hw => ?_⟩,⟨0,fun x _ => (hz x x).le⟩⟩
  exact (hw (Subsingleton.elim _ _)).elim

theorem pivotcert18_neg (hb : PivotForm18Sym B) (hv : B v v < 0)
    (hc : PivotCert18 (pivotform18Next B v) m) : PivotCert18 B m := by
  obtain ⟨⟨F,hF⟩,⟨E,hE⟩⟩ := hc
  refine ⟨⟨(pivotform18P B v).comp F, fun w hw => hF w hw⟩,⟨E,?_⟩⟩
  intro x hx
  rw [pivotform18_split hb hv.ne]
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hv.le (sq_nonneg _)) (hE x hx)

end Selection
