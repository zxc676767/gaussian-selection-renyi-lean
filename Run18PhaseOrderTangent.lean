import Orbit11Convex

/-! The convex entropy tangent at the initial law controls an offset comparison at the second angle. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M A B C β : ℝ}
variable {F G : ℝ → ℝ} {upper : Bool}

theorem phaseorder18_tangent (ha : 1 < α) (hk : 0 < K) (hl : 0 < L) (hm : 0 < M)
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (hc₀ : 0 ≤ c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h₁ : K*a+L*b+M*c = 1) (h₂ : K*A+L*B+M*C = 1)
    (h₃ : K*a^α+L*b^α+M*c^α = K*A^α+L*B^α+M*C^α) :
    L*(b-B)*(a^(α-1)-b^(α-1)) ≤ M*(C-c)*(a^(α-1)-c^(α-1)) := by
  have hx := mul_le_mul_of_nonneg_left (orbit11_tangent ha ha₀ hA) hk.le
  have hy := mul_le_mul_of_nonneg_left (orbit11_tangent ha hb₀ hB) hl.le
  have hz := mul_le_mul_of_nonneg_left (orbit11_tangent ha hc₀ hC) hm.le
  have he := congrArg (fun x => α * a^(α-1)*x) (h₂.trans h₁.symm)
  dsimp only at he
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans ha)
  linarith only [hx,hy,hz,he,h₃]

theorem phaseorder18_gain (ha : 1 < α) (hl : 0 < L) (hc : 0 ≤ c) (hac : c < a)
    (ht : L*(b-B)*(a^(α-1)-b^(α-1)) ≤ M*(C-c)*(a^(α-1)-c^(α-1)))
    (hf : 0 < (b-B)*(a^(α-1)-b^(α-1)-v*(a^(α-1)-c^(α-1)))) :
    0 < v*L*(B-b)+M*(C-c) := by
  have hgap := sub_pos.mpr (rpow_lt_rpow hc hac (sub_pos.mpr ha))
  apply pos_of_mul_pos_left _ hgap.le
  linarith only [ht,mul_pos hl hf]

end Selection
