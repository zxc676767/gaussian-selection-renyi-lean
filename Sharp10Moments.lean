import Sharp10Rule
import Sharp10Form
import Sharp10Bound
import ZoneQError

/-! All three moments have quadrature enclosures of the same
absolute precision, uniformly on the closed strip of real shifts. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


theorem sharp10_quad (hy : |y| ≤ 3) :
    |sharp10Aq y-sharp9P y| ≤ 1/10^50 ∧
    |sharp10Bq y-sharp10B y| ≤ 1/10^50 ∧
    |sharp10Cq y-sharp10C y| ≤ 1/10^50 := by
  have h := sharp10_raw hy
  rw [← sharp10G3_prod] at h
  have hp := nearKernel (nearUniform_law (by decide : 0 < 3)) 0
  have he : sharp9P = momentZoneJ (gaussianK (nearUniform 3) 0) := rfl
  unfold sharp10C sharp10B
  rw [he,(momentZone_second hp y).2.deriv,(momentZone_first hp y).2.deriv]
  exact h

theorem sharp10_bigC (hy : |y| ≤ 3) :
    Sharp10Pair |y| (sharp10C y) (sharp10C 0) 4 1 := by
  apply sharp10_pair_bound sharp10C_diff hy (by norm_num)
  · intro t _
    change |sharp10D t| ≤ 1
    rw [abs_of_pos (sharp10D_pos _)]
    linarith only [sharp10D_upper t]
  rw [abs_of_pos (sharp10C_pos _)]
  have h : sharp10C 0 ≤ 0.414 := sharp9_P2.trans_le sharp9_enclosures.2.2.1.2
  linarith only [h]

theorem sharp10_bigB (hy : |y| ≤ 3) :
    Sharp10Pair |y| (sharp10B y) (sharp10B 0) 13 4 := by
  apply sharp10_pair_bound sharp10B_diff hy (by norm_num) (fun _ ht => (sharp10_bigC ht).1)
  rw [abs_of_pos (sharp10B_pos _)]
  have h : sharp10B 0 ≤ 0.4232 := sharp9_P1.trans_le sharp9_enclosures.2.1.2
  linarith only [h]

theorem sharp10_bigA (hy : |y| ≤ 3) :
    Sharp10Pair |y| (sharp9P y) (sharp9P 0) 40 13 := by
  apply sharp10_pair_bound sharp10P_diff hy (by norm_num) (fun _ ht => (sharp10_bigB ht).1)
  rw [abs_of_pos (sharp10P_pos _),sharp9_P0]
  norm_num

theorem sharp10_boxes (hy : |y| ≤ 3) :
    ZoneQBox (sharp10Aq y) (sharp9P y) 101 (1/10^50) ∧
    ZoneQBox (sharp10Bq y) (sharp10B y) 101 (1/10^50) ∧
    ZoneQBox (sharp10Cq y) (sharp10C y) 101 (1/10^50) := by
  obtain ⟨ha,hb,hc⟩ := sharp10_quad hy
  exact ⟨zoneQ_one ((sharp10_bigA hy).1.trans (by norm_num)) ha,
    zoneQ_one ((sharp10_bigB hy).1.trans (by norm_num)) hb,
    zoneQ_one ((sharp10_bigC hy).1.trans (by norm_num)) hc⟩

end Selection
