import Run18TerminalRelay
import Fill15Final

/-! At the endpoint of the old entropy range, exactly two support
sizes are feasible. The two-value theorem includes the first
extension from two to three labels. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n k : ℕ} {a : ℝ}

theorem anchor18_slots (hn : 2 ≤ n) :
    List12Slot (n+1) (log n) k ↔ k=n ∨ k=n+1 := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have he : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1 < n from hn))
  rw [list12_slot_iff he,exp_log hp,Nat.ceil_natCast]
  omega

theorem anchor18_costs (ha : 1 < a) (hn : 2 ≤ n) :
    list12Cost a (log n) n = orbit11UniformWidth n ∧
    list12Cost a (log n) (n+1) = list12QCost a (log n) (n+1) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have he := log_lt_log hp (Nat.cast_lt.mpr (Nat.lt_succ_self n))
  rw [gaussian15_cost ha]
  constructor
  · rw [list12Endpoints,if_pos rfl]
  rw [list12Endpoints,if_neg he.ne,Nat.add_sub_cancel,if_neg (lt_irrefl _),list12QCost,
    Nat.add_sub_cancel]

theorem anchor18_win (ha : 1 < a) (hn : 2 ≤ n) :
    (List12Win (n+1) a (log n) n ↔ 0 ≤ terminal18Delta n a) ∧
    (List12Win (n+1) a (log n) (n+1) ↔ terminal18Delta n a ≤ 0) := by
  obtain ⟨h₀,h₁⟩ := anchor18_costs ha hn
  have h (r : ℕ) := anchor18_slots (k := r) hn
  rw [terminal18Delta,sub_nonneg,sub_nonpos,← h₀,← h₁]
  have hstart := (h n).mpr (Or.inl rfl)
  have hend := (h (n+1)).mpr (Or.inr rfl)
  refine ⟨⟨fun hw => hw.2 _ hend,fun he => ⟨hstart,?_⟩⟩,
    ⟨fun hw => hw.2 _ hstart,fun he => ⟨hend,?_⟩⟩⟩
  · intro k hk
    rcases (h k).mp hk with h₁|h₁ <;> rw [h₁]
    exact he
  intro k hk
  rcases (h k).mp hk with h₁|h₁ <;> rw [h₁]
  exact he

end Selection
