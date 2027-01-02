import Run18RecoverTailPower
import Run18RecoverTailExists

/-! The conditional probability vector is a global parameter on the
slice with the first entry larger than one half. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {q : Fin n → ℝ} {a h x y w m : ℝ}

theorem recovertail18_unique (hq : Law q) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2)) :
    ∃! x, x ∈ Ioo (0:ℝ) (1/2) ∧ entropy a (recovertail18P q x) = h := by
  obtain ⟨x,hx,he⟩ := recovertail18_exists hq ha hh
  refine ⟨x,⟨hx,he⟩,?_⟩
  rintro y ⟨hy,hf⟩
  have hw : (∑ k, (q k)^a) ∈ Icc (0:ℝ) 1 := ⟨(power_sum_pos hq a).le,power_sum_le_one hq ha⟩
  apply (recovertail18_strict ha hw).injOn hy hx
  have ht := (entropy_fiber_eq_power (recovertail18_law hq (Ioo_subset_Icc_self hy)) ha h).mp hf
  have hs := (entropy_fiber_eq_power (recovertail18_law hq (Ioo_subset_Icc_self hx)) ha h).mp he
  rw [recovertail18_power hq a hy.1.le] at ht
  rw [recovertail18_power hq a hx.1.le] at hs
  exact ht.trans hs.symm

open scoped Classical in
def recovertail18X (a h : ℝ) (q : Fin n → ℝ) :=
  if H : Law q ∧ 1 < a ∧ h ∈ Ioo 0 (log 2) then
    Classical.choose (recovertail18_unique H.1 H.2.1 H.2.2).exists
  else 0

theorem recovertail18_spec (hq : Law q) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2)) :
    recovertail18X a h q ∈ Ioo (0:ℝ) (1/2) ∧
      entropy a (recovertail18P q (recovertail18X a h q)) = h := by
  rw [recovertail18X,dif_pos (show Law q ∧ 1 < a ∧ h ∈ Ioo 0 (log 2) from ⟨hq,ha,hh⟩)]
  exact Classical.choose_spec (recovertail18_unique hq ha hh).exists

end Selection
