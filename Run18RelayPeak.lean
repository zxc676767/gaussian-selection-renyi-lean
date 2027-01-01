import Run18RelayEnds
import Orbit12Update

/-! A single feasible law suffices for the strict peak comparison.
The argument does not require the candidate to be globally optimal. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {k n : ℕ} [NeZero n] {a : ℝ} {q : Fin (n+1) → ℝ}

theorem relay18_peak (ha : 1 < a) (hk : 0 < k) (hd : k ≤ n)
    (he : orbit12Cut n k (orbit11UniformWidth k) ≤ a)
    (hq : Law q) (hw : gaussianWidth q = orbit11UniformWidth k)
    (hh : log k < entropy a q) :
    a < orbit12Cut (n+1) n (orbit11UniformWidth k) := by
  have h0 : orbit11UniformWidth k ∈ Icc 0 (orbit11UniformWidth k) :=
    ⟨relay18_width hk hd,le_rfl⟩
  obtain ⟨p,hp,hc⟩ := (orbit12_cut_small hk hd h0 ha).mpr he
  have hv := orbit12_width_bound hk hd h0
  rw [orbit12_top_uniform] at hv
  have hpn : entropy a p ≤ log k :=
    (entropy_le_log_support hp.1 ha).trans
      (log_le_log (Nat.cast_pos.mpr (support_pos hp.1))
        (Nat.cast_le.mpr (show (positiveSupport p).card ≤ k from hc)))
  have hl : orbit12Inverse false n a (orbit11UniformWidth k) ≤ log k :=
    (hp.level ha).trans_le hpn
  obtain ⟨r,hr⟩ := orbit12_attained false ha (orbit12_width_bound
    (NeZero.pos n) (Nat.le_succ n) hv)
  have hm : IsMaxOn (entropy a)
      {z | Law z ∧ gaussianWidth z = orbit11UniformWidth k} r := hr.2.2
  exact (orbit12_low_strict ha (Nat.le_succ n) hv).mp
    ((hl.trans_lt hh).trans_le ((isMaxOn_iff.mp hm q ⟨hq,hw⟩).trans_eq (hr.level ha).symm))

end Selection
