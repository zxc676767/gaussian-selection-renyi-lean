import Run18CellCover

/-! Bounds at the edge of a mesh interval.  The only finite arithmetic
here uses the 22 noncentral integers, with no floating-point inputs. -/
noncomputable section
open Real Finset
namespace Selection

def cell18Side := circle12Idx.erase 11
def cell18D (i : ℕ) := 4*(circle12Rad i)^2-1
def cell18Inv (i : ℕ) := (400000 : ℕ) / cell18D i + 1
def cell18M (i : ℕ) : ℝ := (circle12Rad i : ℝ)^2-1/4

theorem cell18_data :
    (∀ i ∈ cell18Side, 0 < cell18D i ∧ 400000 ≤ cell18Inv i * cell18D i) ∧
    (∑ i ∈ cell18Side, cell18Inv i) ≤ 400000 ∧
    1000^2 * (∏ i ∈ cell18Side, cell18D i) ≤
      (651*1593350922240000)^2 * 4^22 := by decide +kernel

theorem cell18_cast {i : ℕ} (hi : i ∈ cell18Side) :
    (cell18D i:ℝ) = 4 * cell18M i ∧ 0 < cell18M i := by
  have hp := (cell18_data.1 i hi).1
  have hn : 1 ≤ 4*(circle12Rad i)^2 := by unfold cell18D at hp;omega
  have he : (cell18D i:ℝ) = 4 * cell18M i := by
    rw [cell18D,Nat.cast_sub hn,cell18M]
    push_cast
    ring
  have hc : (0:ℝ) < cell18D i := by exact_mod_cast hp
  exact ⟨he,by linarith only [he,hc]⟩

theorem cell18_sum : (∑ i ∈ cell18Side, 1 / cell18M i) ≤ 4 := by
  have hs : (∑ i ∈ cell18Side, (cell18Inv i:ℝ)) ≤ 400000 := by
    exact_mod_cast cell18_data.2.1
  calc
    _ ≤ ∑ i ∈ cell18Side, (cell18Inv i:ℝ)/100000 := by
      refine sum_le_sum fun i hi => ?_
      have h : 400000 ≤ (cell18Inv i:ℝ) * cell18D i := by
        exact_mod_cast (cell18_data.1 i hi).2
      obtain ⟨he,hp⟩ := cell18_cast hi
      rw [he] at h
      rw [div_le_div_iff₀ hp (by norm_num : (0:ℝ) < 100000)]
      linarith only [h]
    _ ≤ 4 := by rw [←Finset.sum_div];linarith only [hs]

theorem cell18_at_half :
    (∏ i ∈ cell18Side, cell18M i) ≤ (0.651 * 1593350922240000)^2 := by
  have he : (∏ i ∈ cell18Side, (cell18D i:ℝ)) = 4^22 * ∏ i ∈ cell18Side, cell18M i := by
    calc
      _ = ∏ i ∈ cell18Side, 4 * cell18M i := prod_congr rfl fun _ hi => (cell18_cast hi).1
      _ = _ := by rw [prod_mul_distrib,prod_const,show cell18Side.card = 22 by decide +kernel]
  have hh : 1000^2 * (∏ i ∈ cell18Side, (cell18D i:ℝ)) ≤ (651*1593350922240000)^2 * 4^22 := by
    exact_mod_cast cell18_data.2.2
  rw [he] at hh
  linarith only [hh]

end Selection
