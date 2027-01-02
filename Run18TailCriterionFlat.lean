import Run18RecoverTailScale

/-! Uniform conditional laws witness sharpness of the dimension scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {m z : ℝ} {ι : Type*} {F : Filter ι}
variable {b f : ι → ℝ} {N : ι → ℕ}

def tailcriterion18Flat (n : ℕ) (_k : Fin n) := (n:ℝ)⁻¹

theorem tailcriterion18_law (hn : 0 < n) : Law (tailcriterion18Flat n) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  refine ⟨fun _ => (inv_pos.mpr hp).le,?_⟩
  simp only [tailcriterion18Flat,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_inv_cancel₀ hp.ne'

theorem tailcriterion18_log {u : ℝ} (hu : 0 < u) (hn : 0 < n) :
    entropy (1+u) (tailcriterion18Flat n) = log n :=
  (entropy_eq_log_iff (tailcriterion18_law hn) (lt_add_of_pos_right _ hu)).mpr (fun _ => rfl)

theorem tailcriterion18_shift (hb : Tendsto b F (𝓝[>] 0)) (hn : ∀ᶠ i in F, 0 < N i)
    (ht : Tendsto (fun i => b i*log (N i)) F (𝓝 z)) :
    Tendsto (fun i => b i*log (↑(N i+1 : ℕ))) F (𝓝 z) := by
  have hl := ht.add ((tendsto_nhdsWithin_iff.mp hb).1.mul_const (log 2))
  rw [zero_mul,add_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hl ?_ ?_
  · filter_upwards [hn,(tendsto_nhdsWithin_iff.mp hb).2] with i hi hu
    exact mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr hi)
      (Nat.cast_le.mpr (Nat.le_succ _))) (le_of_lt hu)
  filter_upwards [hn,(tendsto_nhdsWithin_iff.mp hb).2] with i hi hu
  have hp : 0 < (N i:ℝ) := Nat.cast_pos.mpr hi
  have hh : (↑(N i+1 : ℕ):ℝ) ≤ (N i:ℝ)*2 := by exact_mod_cast (show N i+1 ≤ N i*2 by omega)
  have hh' := log_le_log (show 0 < (↑(N i+1:ℕ):ℝ) from Nat.cast_pos.mpr (Nat.succ_pos _)) hh
  rw [log_mul hp.ne' (by norm_num)] at hh'
  have ht' := mul_le_mul_of_nonneg_left hh' (show 0 ≤ b i from le_of_lt hu)
  rwa [mul_add] at ht'

end Selection
