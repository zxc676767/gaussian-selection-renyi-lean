import Run18RarePivot
import Run18RareRange
import Run18FloorRate
import Run18FloorMesh
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def rare18N (b : ℝ) := ⌈exp (dagger18Z/(2*b))⌉₊
def rare18H (b : ℝ) := exp (-(rare18D/(2*b)))
def rare18U (b : ℝ) := floor18U (rare18N b-1) b

instance rare18_nonzero (b : ℝ) : NeZero (rare18N b) :=
  ⟨(Nat.ceil_pos.mpr (exp_pos _)).ne'⟩

theorem rare18_mesh {b : ℝ} (hb : 0 < b) :
    1 < rare18N b ∧ dagger18Z ≤ floor18U (rare18N b) b ∧
    dagger18Z-2*b*log 2 ≤ rare18U b ∧ rare18U b ≤ dagger18Z := by
  have hp : 0 < 2*b := by positivity
  let n := rare18N b
  let t := dagger18Z/(2*b)
  have ht : 0 < t := div_pos (floor18_z_pos.trans dagger18_point.bounds.1) hp
  have hn : 1 < n := Nat.lt_ceil.mpr (by simpa using Real.one_lt_exp_iff.mpr ht)
  have he : dagger18Z ≤ floor18U n b := by
    rw [floor18U,mul_comm,←div_le_iff₀ hp]
    exact (le_log_iff_exp_le (Nat.cast_pos.mpr (by omega))).mpr (Nat.le_ceil _)
  refine ⟨hn,he,(sub_le_sub_right he _).trans (floor18_mesh hn hb).1,?_⟩
  have hl : (↑(n-1 : ℕ):ℝ) < exp t :=
    Nat.lt_ceil.mp (show n-1 < ⌈exp t⌉₊ by change n-1 < n;omega)
  rw [rare18U,floor18U,mul_comm]
  exact (le_div_iff₀ hp).mp ((log_lt_iff_lt_exp (Nat.cast_pos.mpr (by omega))).mpr hl).le

theorem rare18_level {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) (hs : 2*b ≤ rare18D) :
    Rare18Level b (rare18H b) ∧ rare18T b (rare18H b) = rare18D := by
  have h : 1 ≤ rare18D/(2*b) := (one_le_div (by positivity)).mpr hs
  have hh : rare18H b < log 2 := by
    rw [rare18H,exp_neg,←one_div]
    have hl : 2 ≤ exp (rare18D/(2*b)) := by linarith only [h,add_one_le_exp (rare18D/(2*b))]
    exact (one_div_le_one_div_of_le (by norm_num) hl).trans_lt (by linarith only [log_two_gt_d9])
  refine ⟨⟨⟨hb,hu⟩,exp_pos _,hh⟩,?_⟩
  rw [rare18T,rare18H,log_exp]
  field_simp

end Selection
