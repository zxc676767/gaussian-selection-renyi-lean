import Run18ValueTail
import TwoLevelLaw

noncomputable section
open Set Finset
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {b c : ℝ}

theorem value18_shape (hn : 1 < n) (hp : Law p) (ht : TwoMass p 1 (n-1) b c) :
    b ∈ Ioo (0:ℝ) 1 ∧ Active p id ∧
    ∃ i, p i = b ∧ ∀ a : Fin n → ℝ, (∑ j, p j * a j) = b*a i + (1-b)*value18A i a := by
  have hm : 0 < (↑(n-1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs : positiveSupport p = Finset.univ := by
    apply eq_univ_of_card
    rw [ht.support_card,Fintype.card_fin]
    omega
  have hf (j : Fin n) : 0 < p j := mem_positiveSupport.mp (by rw [hs]; exact mem_univ j)
  have hc := ht.total.mp hp
  rw [Nat.cast_one,one_mul] at hc
  refine ⟨⟨ht.px,by linarith only [hc,mul_pos hm ht.1]⟩,⟨hf,fun _ _ => rfl⟩,?_⟩
  obtain ⟨i,hi⟩ := card_eq_one.mp ht.2.2.1
  have hbi : p i = b := mem_massClass.mp (by rw [hi]; exact mem_singleton_self _)
  refine ⟨i,hbi,fun a => ?_⟩
  have hh : (∑ j ∈ univ.erase i, p j*a j) = c * ∑ j ∈ univ.erase i, a j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' : p j ≠ b := by
      intro h
      have hv := mem_massClass.mpr h
      rw [hi,Finset.mem_singleton] at hv
      exact (mem_erase.mp hj).1 hv
    rw [((ht.2.2.2.2 j).resolve_left hj').resolve_right (hf j).ne']
  rw [←add_sum_erase _ _ (mem_univ i),hbi,hh,value18A,
    show 1-b = (↑(n-1 : ℕ) : ℝ)*c by linarith only [hc],mul_comm (↑(n-1 : ℕ) : ℝ) c,mul_assoc c,
    mul_div_cancel₀ _ hm.ne']

end Selection
