import D16Single
import D16Variation
import Triad11Witness
import Triad11Narrow
import Step11Closed

noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {α h T η : ℝ} {i j k : Fin n}

set_option maxHeartbeats 4500000 in
theorem PriceSolution.d16_triad11_tilt (hs : PriceSolution α h u c) (ha : 1 < α)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hdia : D16 α u c) :
    Triad11Witness α u c i j k := by
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  obtain ⟨htop,hx,hy,hm1,_,_,_,_,_,_,_,_,Λ,hΛ,hx',hy',_,hD,_,ht,_⟩ :=
    hs.d16_curve10_final_variation quad10_closed ha hj hjk hki hm hdia
  let x := -c k
  let y := c k-c j
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hl : logGap (gaussianJ u c) x = log (u i/u k) := by
    unfold x
    rw [logGap, neg_neg,← htop,← hs.mass i hi,← hs.mass k hk]
  have hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = log (u k/u j) := by
    rw [hl,logGap,show -(x+y) = c j by unfold x y;ring,
      ← htop,← hs.mass i hi,← hs.mass j hj,
      log_div hi.ne' hj.ne',log_div hi.ne' hk.ne',log_div hk.ne' hj.ne']
    ring
  refine ⟨htop,hx,hy,hl,hr,Λ,hΛ,hx',hy',
    triad11_obstruction hs.law hx hy (sub_pos.mpr ha) hΛ hl hr hx' hy' ?_⟩
  exact ht.trans ((div_le_div_of_nonneg_left
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hD.le)) zero_lt_one hm1).trans_eq (div_one _))

theorem d16_middle (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hn : (positiveSupport u).card = 3) :
    ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k := by
  intro l hl hi hj'
  have hl' := mem_positiveSupport.mpr hl
  rw [anchor11_support hj hjk hki hn] at hl'
  simp only [Finset.mem_insert,Finset.mem_singleton] at hl'
  exact congrArg u ((hl'.resolve_left hi).resolve_right hj')

/-- A strict quantitative cutoff using just the one diagonal direction.
No extremum assumption, and no upper bound on the order, is required. -/
theorem PriceSolution.d16_cut (hs : PriceSolution α h u c) (ha : 1 < α)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hn : (positiveSupport u).card = 3) (hdia : D16 α u c) :
    c i = 0 ∧ 0.006 < -c j ∧ α < triadOrder-4.5/10^14 ∧ h < log 3-0.00000036 := by
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  have ht := hs.d16_triad11_tilt ha hj hjk hki (d16_middle hj hjk hki hn) hdia
  have h0 := ht.1
  have hg := hs.triad11_narrow ha hn hj hjk hki h0 (hs.triad11_points ha hj hjk hki ht)
  have hh := hs.triad11_entropy_cap hs.law hn ha hs.level (by norm_num) (by norm_num) hj hg
  refine ⟨h0,hg,?_,by linarith only [hh]⟩
  rcases le_or_gt (123/100) α with h|h
  · have hw := hs.triad11_rigidity sharp10_matches h hn hj hjk hki
    rw [h0,zero_sub] at hw
    linarith only [hw,pow_le_pow_left₀ (by norm_num) hg.le 2]
  linarith only [h,triad_interval.1]

theorem PriceSolution.d16_raw_cut (hs : PriceSolution α h u c) (ha : 1 < α)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hn : (positiveSupport u).card = 3)
    (hT : 0 < T) (hc : ∀ l ∈ positiveSupport u, c l = η + T * (u l)^(α-1))
    (hw : diagonalTest α T u c (blockStep u i j 1 ((c k-c j)/(c i-c k)))) :
    c i = 0 ∧ 0.006 < -c j ∧ α < triadOrder-4.5/10^14 ∧ h < log 3-0.00000036 :=
  hs.d16_cut ha hj hjk hki hn
    (d16_one hj hjk hki hn (hs.ordered ha (hj.trans hjk) hki) hT hc hw)

end Selection