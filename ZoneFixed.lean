import ZoneReference
import ZoneQExist

/-! A fixed ordered Gauss rule and one closed arithmetic proposition,
with neither free nodes nor free weights. -/
noncomputable section
open Set
namespace Selection

def zoneX : Fin 64 → ℝ := zoneQ_exists_ordered.choose

def zoneW := zoneQWeight (-1) 1 zoneX

theorem zoneX_rule : ZoneRule zoneX := zoneQ_exists_ordered.choose_spec.2.2

theorem zoneX_order : StrictMono zoneX := zoneQ_exists_ordered.choose_spec.1

theorem zoneX_interior (j : Fin 64) : zoneX j ∈ Ioo (-1:ℝ) 1 :=
  zoneQ_exists_ordered.choose_spec.2.1 j

theorem zone_fixed_rule : ZoneQBase zoneW zoneX := zoneQ_gauss zoneX_rule

def zoneActual (j : ZoneJob) := zoneTable zoneW zoneX j

def zoneNormalized (j : ZoneJob) : ℕ → ℝ :=
  zoneD 8192 (zoneLift 8192 384 (zoneCoeff 384 (zoneActual j)))

def zoneCoeff32 : Prop := ∀ j ∈ zoneJobs, ∀ k ≤ 8192, (1:ℝ)/10^18 ≤ zoneNormalized j k

theorem zone_normalized_iff {P : Polynomial ℝ} {k M : ℕ} (hk : k ≤ M) :
    (1:ℝ)/10^18 ≤ zoneD M P k ↔ (M.choose k : ℝ)*(1/10^18) ≤ P.coeff k := by
  have hp : (0:ℝ) < M.choose k := by exact_mod_cast Nat.choose_pos hk
  rw [zoneD,le_div_iff₀ hp,mul_comm]

theorem zone_table_iff : zoneCoeff32 ↔ ZoneArithmetic zoneW zoneX := by
  constructor
  · exact fun h j hj k hk => (zone_normalized_iff hk).mp (h j hj k hk)
  exact fun h j hj k hk => (zone_normalized_iff hk).mpr (h j hj k hk)

end Selection
