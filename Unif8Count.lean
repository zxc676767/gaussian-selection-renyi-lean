import Rank8Global
import Reg8Reduced

noncomputable section
open Real Set Finset
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h T η p q x y β : ℝ} {i j k : Fin n}

theorem unif8_log {N S : ℝ} (hN : 1 ≤ N) (hS : 0 < S)
    (h : N-1 ≤ S * √(2*π) * exp (S^2/2)) :
    log (2*N) ≤ 100 + 0.6*S^2 := by
  have h1 : √(2*π) ≤ 3 := sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_lt_four]⟩
  have he : 1 ≤ exp (S^2/2) := by linarith [add_one_le_exp (S^2/2),sq_nonneg S]
  have h2 : 2*N ≤ (2+6*S)*exp (S^2/2) := by
    linarith only [h,he,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hS.le)
      (exp_pos (S^2/2)).le]
  have h3 : 2+6*S ≤ exp (100+0.1*S^2) := by
    linarith only [sq_nonneg (S-30),add_one_le_exp (100+0.1*S^2)]
  apply (log_le_iff_le_exp (by linarith : 0 < 2*N)).mpr
  rw [show 100+0.6*S^2 = 100+0.1*S^2+S^2/2 by ring,exp_add]
  exact h2.trans (mul_le_mul_of_nonneg_right h3 (exp_pos _).le)

theorem PriceSolution.unif8_count (hs : PriceSolution α h u c)
    (ha : 1 < α) (hb : α-1 ≤ 0.000000001)
    (hu : (α-1)*(gaussianM u c 0)^2 ≤ 0.00002)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hx : 0 < x) (hck : c k = -x) (hl : logGap (gaussianJ u c) x = p)
    (hp : (α-1)*p ≤ 0.003) :
    (α-1)*log (2*((positiveSupport u).card:ℝ)) ≤ 0.004 := by
  have hok := mem_positiveSupport.mpr hj
  have ht (l) (he : l ∈ (positiveSupport u).erase j) : -x ≤ c l := by
    obtain ⟨hne,hu'⟩ := mem_erase.mp he
    rw [← hck]
    apply hs.rank_le ha (hj.trans hjk)
    by_cases heq : l = i
    · rw [heq]; exact hki.le
    exact (hm l (mem_positiveSupport.mp hu') heq hne).ge
  have hc := compact_label_bound hs.law (v := c) (a := -x) (L := gaussianM u c x)
    (by rw [neg_neg]) (erase_subset j (positiveSupport u)) ht
  rw [card_erase_of_mem hok,Nat.cast_sub (support_pos hs.law),Nat.cast_one] at hc
  have hg := profile_square_growth hs.law hx (show (0:ℝ) < 1 by norm_num)
    (fun s _ => gaussianM_deriv_lt_one hs.law c s)
  rw [hl] at hg
  have hn : (1:ℝ) ≤ (positiveSupport u).card := by exact_mod_cast (show 1 ≤ _ from support_pos hs.law)
  have hb' := sub_pos.mpr ha
  have hh := unif8_log hn (gaussianM_pos hs.law c x) hc
  linarith only [hb,hu,hp,mul_le_mul_of_nonneg_left hh hb'.le,mul_lt_mul_of_pos_left hg hb']

end Selection
