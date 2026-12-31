import Anchor11Jensen
import Anchor11Gap

/-! The binary entropy comparison for a three-point law, including arbitrary zero padding. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open Profiles
variable {a b c α β q : ℝ}

theorem anchor11_discount (hb : 0 < β) (hu : β ≤ 1/4) (hq : 21/4 ≤ q) :
    2.7*β ≤ 1-exp (-(β*q)) := by
  have h1 : 1+β*(21/4)+(β*(21/4))^2/2 ≤ exp (β*q) :=
    (quadratic_le_exp_of_nonneg (show 0 ≤ β*(21/4) by positivity)).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq hb.le))
  have h2 := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ 1-2.7*β by linarith only [hu])
  rw [exp_neg,←one_div,le_sub_comm,div_le_iff₀ (exp_pos _)]
  linarith only [h2,hb, mul_le_mul_of_nonneg_left hu hb.le,
    mul_le_mul_of_nonneg_left hu (sq_nonneg β)]

theorem anchor11_power (ha : 1 < α) (hu : α ≤ 1.25) (hc : 0 < c)
    (hcb : c < b) (hba : b < a) (hs : a+b+c = 1) (hq : 21/4 ≤ log (b/c))
    (hg : (a-b)^2 < 11.7*b*c) :
    a^α+b^α+c^α + (α-1)*b^(α-1)*c/25 < 2*(1/2:ℝ)^α := by
  have hb := hc.trans hcb
  have hβ := sub_pos.mpr ha
  have hq' := anchor11_discount hβ (by linarith only [hu]) hq
  have hcc : c^α = b^(α-1)*c*exp (-((α-1)*log (b/c))) := by
    rw [rpow_def_of_pos hc,rpow_def_of_pos hb,log_div hb.ne' hc.ne',
      ← exp_log hc,log_exp,← exp_add,←exp_add]
    congr 1
    ring
  have ht : c^α ≤ b^(α-1)*c*(1-2.7*(α-1)) := by
    rw [hcc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hq'])
      (mul_pos (rpow_pos_of_pos hb _) hc).le
  have hj := anchor11_jensen ha (by linarith only [hu]) hb hba.le
  have hp : 0 < α*(α-1)*b^(α-1-1) := mul_pos
    (mul_pos (zero_lt_one.trans ha) hβ) (rpow_pos_of_pos hb _)
  have hk : b^(α-1-1) * b = b^(α-1) := by
    rw [rpow_sub hb, rpow_one,div_mul_cancel₀ _ hb.ne']
  have hr : a^α+b^α-2*((a+b)/2)^α < (α-1)*b^(α-1)*c*(11.7*α/4) := by
    refine hj.trans_lt ((div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hg hp)
      (by norm_num : (0:ℝ)<4)).trans_eq ?_)
    rw [←hk]
    ring
  have hv := mul_le_mul_of_nonneg_left hu (mul_pos (mul_pos hβ (rpow_pos_of_pos hb (α-1))) hc).le
  linarith only [anchor11_half ha hb hc hba.le hs,hr,ht,hv,
    mul_pos (mul_pos hβ (rpow_pos_of_pos hb (α-1))) hc]

theorem anchor11_power_exp (α : ℝ) : 2*(1/2:ℝ)^α = exp ((1-α)*log 2) := by
  rw [one_div,inv_rpow (by norm_num : (0:ℝ) ≤ 2),←div_eq_mul_inv]
  rw [show (1-α)*log 2 = log 2*(1-α) by ring,←rpow_def_of_pos
    (by norm_num : (0:ℝ) < 2),rpow_sub (by norm_num : (0:ℝ) < 2),rpow_one]

variable {n : ℕ} {u : Fin n → ℝ} {i j k : Fin n}

theorem anchor11_support (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hs : (positiveSupport u).card = 3) :
    positiveSupport u = {i,k,j} := by
  have hij : i ≠ j := fun e => (hjk.trans hki).ne (congrArg u e.symm)
  have hik : i ≠ k := fun e => hki.ne (congrArg u e.symm)
  have hkj : k ≠ j := fun e => hjk.ne (congrArg u e.symm)
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro l hl
    simp only [Finset.mem_insert,Finset.mem_singleton] at hl
    apply mem_positiveSupport.mpr
    rcases hl with rfl|rfl|rfl
    · exact (hj.trans hjk).trans hki
    · exact hj.trans hjk
    · exact hj
  rw [hs]
  simp [hik,hij,hkj]

theorem anchor11_entropy (ha : 1 < α) (hu : α ≤ 1.25) (hp : Law u)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hs : (positiveSupport u).card = 3) (hq : 21/4 ≤ log (u k/u j))
    (hg : (exp (log (u i/u k))-1)^2*exp (log (u k/u j)) < 11.7) :
    log 2 + u j/100 < entropy α u := by
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hij : i ≠ j := fun e => (hjk.trans hki).ne (congrArg u e.symm)
  have hik : i ≠ k := fun e => hki.ne (congrArg u e.symm)
  have hkj : k ≠ j := fun e => hjk.ne (congrArg u e.symm)
  have hs' := anchor11_support hj hjk hki hs
  have hn := sum_positiveSupport hp
  have hr : ∑ i ∈ positiveSupport u, u i ^ α = ∑ i, u i ^ α := by
    apply Finset.sum_filter_of_ne
    intro l _ hl
    by_contra! h
    have hu' := le_antisymm h (hp.1 l)
    exact hl (hu' ▸ Real.zero_rpow (by linarith only [ha] : α ≠ 0))
  rw [hs',Finset.sum_insert (by simp [hik,hij]),Finset.sum_insert (by simp [hkj]),
    Finset.sum_singleton,← add_assoc] at hn hr
  have hl : 12 ≤ exp (log (u k/u j)) :=
    (show (12:ℝ) ≤ 13.75 by norm_num).trans
      (anchor11_exp21.trans (exp_le_exp.mpr (by linarith only [hq])))
  have hs2 : exp (log (u i/u k)) < 2 := by
    by_contra! h
    have hh := pow_le_pow_left₀ zero_le_one (show 1 ≤ exp (log (u i/u k))-1 by
      linarith only [h]) 2
    linarith only [hg,mul_le_mul hh hl (by norm_num) (sq_nonneg _)]
  rw [exp_log (div_pos hi hk),div_lt_iff₀ hk] at hs2
  have hbk : 1/4 ≤ u k := by linarith only [hs2,hn,hjk]
  rw [exp_log (div_pos hi hk),exp_log (div_pos hk hj)] at hg
  have hg' : (u i-u k)^2 < 11.7*u k*u j := by
    rw [div_sub_one hk.ne',div_pow,div_mul_div_comm,
      div_lt_iff₀ (mul_pos (pow_pos hk _) hj)] at hg
    apply lt_of_mul_lt_mul_right _ hk.le
    linarith only [hg]
  have ht := anchor11_power ha hu hj hjk hki hn hq hg'
  rw [hr,anchor11_power_exp] at ht
  have hb' := hbk.trans (Real.self_le_rpow_of_le_one hk.le (law_le_one hp k)
    (by linarith only [hu] : α-1 ≤ 1))
  have hβ := sub_pos.mpr ha
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' hβ.le) hj.le
  have h0 : exp ((1-α)*log 2) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_neg.mpr ha).le
      (log_nonneg (by norm_num)))
  have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp ((1-α)*(u j/100)))
    (exp_pos ((1-α)*log 2)).le
  have h2 := mul_le_mul_of_nonneg_right h0 (mul_pos hβ hj).le
  rw [entropy,lt_div_iff_of_neg (sub_neg.mpr ha),mul_comm,← exp_lt_exp,
    exp_log (power_sum_pos hp α),mul_add,exp_add]
  linarith only [ht,hv,h1,h2]

end Selection
