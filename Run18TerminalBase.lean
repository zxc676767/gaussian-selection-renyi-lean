import Run18RelayEquivalence
import Run18AtlasStable

/-! The terminal comparison at entropy log n in dimension n+1.
The dimension index below is the size of the old uniform support.
The variable a is the full order. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def terminal18Delta (n : ℕ) (a : ℝ) :=
  list12QCost a (log n) (n+1) - orbit11UniformWidth n

variable {n : ℕ} [NeZero n] {a : ℝ}

omit [NeZero n] in
theorem terminal18_old (ha : 1 < a) (n : ℕ) [NeZero n] :
    orbit11Answer false n a (log n) = orbit11UniformWidth n := by
  have hn := NeZero.pos n
  have hl : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  obtain ⟨p,hp⟩ := orbit11_min_achieved (n := n) ha ⟨hl,le_rfl⟩
  have hcard : (positiveSupport p).card = n := by
    have hu := entropy_support_lower_bound hp.1 ha
    rw [hp.2.1,exp_log (Nat.cast_pos.mpr hn),Nat.ceil_natCast] at hu
    exact le_antisymm (by simpa using (positiveSupport p).card_le_univ) hu
  rw [hp.width12 ha,orbit12_uniform_value ha hn hp.1 hp.2.1 hcard]

theorem terminal18_height (ha : 1 < a) :
    relay18End n ≤ a ↔
    orbit11Answer false (n+1) a (log n) = orbit11UniformWidth n := by
  have hn := NeZero.pos n
  have hd := Nat.le_succ n
  have hw : orbit11UniformWidth n ∈ Icc 0 (orbit11UniformWidth n) :=
    ⟨relay18_width hn hd,le_rfl⟩
  have h0 : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  have hx := orbit12_left false ha (show log (n:ℝ) ∈ Icc 0 (log (n:ℝ)) from ⟨h0,le_rfl⟩)
  rw [terminal18_old ha] at hx
  have hy := log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hd)
  rw [relay18End,←orbit12_cut_small hn hd hw ha,←orbit12_low_eq ha hd hw,hx]
  constructor
  · intro he
    exact (congrArg (orbit11Answer false (n+1) a) he).trans
      (orbit12_right false ha (orbit12_width_bound hn hd hw)).2
  intro he
  have hl := orbit12_left false ha (show log (n:ℝ) ∈ Icc 0 (log (↑(n+1):ℝ)) from ⟨h0,hy⟩)
  rw [he] at hl
  exact hl.symm

theorem terminal18_nonneg (ha : 1 < a) (hn : 3 ≤ n) :
    0 ≤ terminal18Delta n a ↔ relay18End n ≤ a := by
  have hl : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [terminal18Delta,sub_nonneg,terminal18_height ha,
    list12_next_value ha hn hl le_rfl,terminal18_old ha,min_eq_left_iff]

end Selection
