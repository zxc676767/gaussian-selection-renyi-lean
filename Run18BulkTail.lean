import Run18GroupScreen

/-! Control of the complementary power sum using the original
masses, without division by a possibly vanishing tail mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {u q : Fin n → ℝ} {a b w δ : ℝ} {k : Fin n}

theorem bulk18_least [NeZero n] (hu : Law u) (hk : ∀ i, u k ≤ u i) :
    u k ≤ 1/(n:ℝ) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hk i)
  rw [hu.2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rwa [le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos n)),mul_comm]

theorem bulk18_tail_sum (hq : Law q) (hb : b ∈ Ioo (0:ℝ) 1)
    (ha : 1 < a) (hh : ∀ i, (1-b)*q i ≤ w) :
    (1-b)^a * (∑ i, q i^a) ≤ w^(a-1) := by
  have h₁ := sub_nonneg.mpr hb.2.le
  have hd := sub_nonneg.mpr ha.le
  have he (i) : (1-b)^a * q i^a ≤ q i*w^(a-1) := by
    rw [← mul_rpow h₁ (hq.1 i)]
    have ht := mul_nonneg h₁ (hq.1 i)
    have hx : ((1-b)*q i)^a = (1-b)*q i*((1-b)*q i)^(a-1) := by
      simpa only [rpow_one,show 1+(a-1)=a by ring] using
        (rpow_add_of_nonneg ht (by norm_num : (0:ℝ) ≤ 1) hd)
    rw [hx]
    exact mul_le_mul (mul_le_of_le_one_left (hq.1 i) (sub_le_self _ hb.1.le))
      (rpow_le_rpow ht (hh i) hd) (rpow_nonneg ht _) (hq.1 i)
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)).trans_eq
    (by rw [← Finset.sum_mul,hq.2,one_mul])

theorem bulk18_tail (hq : Law q) (hb : b ∈ Ioo (0:ℝ) 1) (ha : 1 < a)
    (ht : a ≤ 2) (hw : 0 ≤ w) (hh : ∀ i, (1-b)*q i ≤ w)
    (hd : 0 < δ) (hx : δ ≤ b) :
    group18Tail a b q ≤ w^(a-1)/δ := by
  have hs := self_le_rpow_of_le_one hb.1.le hb.2.le (by linarith only [ht] : a-1 ≤ 1)
  have he := (hx.trans hs).trans (le_mul_of_one_le_left (rpow_nonneg hb.1.le _) ha.le)
  exact div_le_div₀ (rpow_nonneg hw _) (bulk18_tail_sum hq hb ha hh) hd he

end Selection
