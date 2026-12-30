import Cert8Identity
import Cert8Circle
import ZoneReduced
import GridFixedSum

/-! Reduction of the original finite coefficient goals. The bound
on the 384 residuals is the only premise per row. -/
noncomputable section
open Polynomial Finset
namespace Selection

def Cert8TightNode (i : Fin 31) (j : Fin 384) : Prop :=
  |gridFixedTable (zoneJobAt i.castSucc) j.val -
    zoneCosFit 384 (cert8LongFit i) (zoneAngle 384 j.val)| ≤ 1/10^35

def Cert8Tight : Prop := ∀ i j, Cert8TightNode i j

theorem cert8_difference (a b : ℕ → ℝ) (M N : ℕ) :
    zoneLift M N (fun i => a i-b i) = zoneLift M N a-zoneLift M N b := by
  simp only [zoneLift,map_sub,sub_mul,sum_sub_distrib]

theorem cert8_dct {a v : ℕ → ℝ} {k : ℕ} (hk : k ≤ 8192)
    (h : ∀ j < 384, |v j-zoneCosFit 384 a (zoneAngle 384 j)| ≤ 1/10^35) :
    |(zoneLift 8192 384 (zoneCoeff 384 v)).coeff k -
      (zoneLift 8192 384 a).coeff k| ≤ (4:ℝ)/10^18*(8192:ℕ).choose k := by
  rw [← coeff_sub,← cert8_difference]
  have hf (i : ℕ) (hi : i < 384) := zone_coeff_error hi h
  apply (cert8_stability (a := fun i => zoneCoeff 384 v i-a i)
    hf (by norm_num) (by decide) (by decide) hk).trans
  exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

theorem cert8_row (i : Fin 31) (h : ∀ j, Cert8TightNode i j) :
    ZoneRow i.castSucc := by
  let f := zoneActual (zoneJobAt i.castSucc)
  have hr (j : ℕ) (hj : j < 384) :
      |f j-zoneCosFit 384 (cert8LongFit i) (zoneAngle 384 j)| ≤ 1/10^35 := by
    unfold f
    rw [grid_fixed_actual (zoneJobAt_mem _)]
    exact h ⟨j,hj⟩
  intro k
  have hk : k.val ≤ 8192 := Nat.le_of_lt_succ k.isLt
  apply (zone_normalized_iff hk).mpr
  change ((8192:ℕ).choose k.val:ℝ)*(1/10^18) ≤
    (zoneLift 8192 384 (zoneCoeff 384 f)).coeff k.val
  linarith only [cert8_margin i k.val,(abs_le.mp (cert8_dct hk hr)).1]

theorem cert8_original (h : Cert8Tight) : zoneCoeff31 :=
  fun i => cert8_row i (h i)

theorem PriceSolution.two_of_tight {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}
    (hs : PriceSolution α h p v) (ha : 1.23 ≤ α) (hn : 4 ≤ (positiveSupport p).card)
    (hc : Cert8Tight) : (positiveMasses p).card ≤ 2 :=
  hs.two_of_31 ha hn (cert8_original hc)

end Selection
