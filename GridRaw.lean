import GridNat

/-! The numerators use nonnegative integer arithmetic even at negative
arguments. gridHead + a * gridUnit - b * gridUnit is the signed numerator
of the reciprocal approximation at (a-b)/gridD. -/
noncomputable section
namespace Selection

def gridHead (m : ℕ) : ℕ :=
  125331413731550025 * gridNum 0 m 52 * gridDen 1 52 * gridD

def gridUnit (m : ℕ) : ℕ := 10^17 * gridNum 1 m 52 * gridDen 0 52

def gridScale : ℕ := 10^17 * gridDen 0 52 * gridDen 1 52 * gridD

def gridTest (m a b l u : ℕ) : Prop :=
  l * (10^11 * (gridHead m + a * gridUnit m) + gridScale) ≤
    10^20 * gridScale + l * (10^11 * (b * gridUnit m)) ∧
  10^20 * gridScale + u * (10^11 * (b * gridUnit m) + gridScale) ≤
    u * (10^11 * (gridHead m + a * gridUnit m))

instance gridTestDec (m a b l u : ℕ) : Decidable (gridTest m a b l u) := by
  unfold gridTest
  infer_instance

theorem gridScale_pos : 0 < gridScale := by
  unfold gridScale
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (gridDen_pos _ _))
    (gridDen_pos _ _)) (by decide)

theorem grid_eval (m a b : ℕ) {x : ℝ} (hx : x*gridD = (a:ℝ)-b)
    (hm : (x*gridD)^2 = (m:ℝ)^2) :
    (gridHead m:ℝ) + a * (gridUnit m:ℝ) =
      (125331413731550025/100000000000000000 * gridSum 0 52 x + x*gridSum 1 52 x) *
        gridScale + b * (gridUnit m:ℝ) := by
  unfold gridHead gridUnit gridScale
  push_cast
  rw [← gridNum_eq 0 m 52 hm, ← gridNum_eq 1 m 52 hm]
  rw [show (a:ℝ) = x*gridD + b by linarith only [hx]]
  ring

end Selection
