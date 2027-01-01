import Run18RaceWitness
import Run18RareRate

noncomputable section
open Real Filter Set
open scoped Topology
namespace Selection

theorem race18_round {b v : ℝ} {n : ℕ} (hb : 0 < b) (hn : 1 < n)
    (hv : 0 ≤ v) (hu : v ≤ floor18U n b) :
    ∃ r : ℕ, 1 < r ∧ r ≤ n ∧ v - 2*b*log 2 ≤ floor18U (r-1) b ∧ floor18U (r-1) b ≤ v := by
  rcases hv.eq_or_lt with he|he
  · subst v
    have h2 := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    refine ⟨2,by decide,hn,?_⟩
    rw [show 2-1 = (1:ℕ) by decide,floor18U,Nat.cast_one,log_one,mul_zero]
    exact ⟨sub_le_self _ (by positivity),le_rfl⟩
  have hp : 0 < 2*b := by positivity
  let t := v/(2*b)
  let r := ⌈exp t⌉₊
  have ht := div_pos he hp
  have hr : 1 < r := Nat.lt_ceil.mpr (by simpa using Real.one_lt_exp_iff.mpr ht)
  have hg : t ≤ log n := (div_le_iff₀ hp).mpr (by rw [mul_comm];exact hu)
  have hrn : r ≤ n := Nat.ceil_le.mpr ((le_log_iff_exp_le (Nat.cast_pos.mpr (by omega))).mp hg)
  have he' : v ≤ floor18U r b := by
    rw [floor18U,mul_comm,←div_le_iff₀ hp]
    exact (le_log_iff_exp_le (Nat.cast_pos.mpr (by omega))).mpr (Nat.le_ceil _)
  refine ⟨r,hr,hrn,(sub_le_sub_right he' _).trans (floor18_mesh hr hb).1,?_⟩
  have hl : (↑(r-1 : ℕ):ℝ) < exp t :=
    Nat.lt_ceil.mp (show r-1 < ⌈exp t⌉₊ by change r-1 < r;omega)
  rw [floor18U,mul_comm]
  exact (le_div_iff₀ hp).mp ((log_lt_iff_lt_exp (Nat.cast_pos.mpr (by omega))).mpr hl).le

end Selection
