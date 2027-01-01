import Tail18Band
import NearEffective

/-! A bound for the distance of the two-block threshold above log j. -/
noncomputable section
open Real Set
namespace Selection

variable {n j l : ℕ} {a d b : ℝ}

theorem tail18_bound (hj : 0 < j) (hl : 0 < l) (ha : 1 < a)
    (hd : 0 < d) (hsmall : ((j:ℝ)+l)*d < 1) :
    tail18Level j l a d < log j - a/(a-1)*log (1-l*d) := by
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hx := tail18_position hj hl hd hsmall
  have hx' := (show 0 < (j:ℝ)/(j+l) by positivity).trans hx.1
  have hpos := div_pos hx' hj'
  have hz := div_pos (sub_pos.mpr hx.2) hl'
  have ht : (j:ℝ)*((1-(l:ℝ)*d)/j)^a < twoPower j l a (1-l*d) :=
    lt_add_of_pos_right _ (mul_pos hl' (rpow_pos_of_pos hz _))
  have hlog := log_lt_log (mul_pos hj' (rpow_pos_of_pos hpos _)) ht
  rw [log_mul hj'.ne' (rpow_pos_of_pos hpos _).ne',log_rpow hpos,
    log_div hx'.ne' hj'.ne'] at hlog
  have he : a/(a-1)*(1-a) = -a := by
    rw [← neg_sub a 1,mul_neg,div_mul_cancel₀ _ (sub_pos.mpr ha).ne']
  rw [tail18Level,div_lt_iff_of_neg (sub_neg.mpr ha)]
  linarith only [hlog,congrArg (fun t : ℝ => t*log (1-l*d)) he]

def tail18D (n : ℕ) (b : ℝ) : ℝ := log n + 1/(25*b)

theorem tail18_scale (hn : 1 < n) (hb : 0 < b) (hs : b*n ≤ 1/2000) :
    b*(2+(8/3)*log (2*(n:ℝ))+2*tail18D n b) ≤ 1/10 ∧
      (n:ℝ)*exp (-tail18D n b) = exp (-(1/(25*b))) ∧
      (n:ℝ)*exp (-tail18D n b) < 1 := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hpos := zero_lt_one.trans hn'
  have he : (n:ℝ)*exp (-tail18D n b) = exp (-(1/(25*b))) := by
    rw [tail18D,neg_add,exp_add,exp_neg,exp_log hpos,← mul_assoc,
      mul_inv_cancel₀ hpos.ne',one_mul]
  refine ⟨?_,he,he.trans_lt (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))⟩
  have hr : b*(2*(1/(25*b))) = 2/25 := by field_simp; ring
  unfold tail18D
  linarith only [hr,hs,hb,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hpos) hb.le,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show 0 < 2*(n:ℝ) by positivity)) hb.le]

end Selection

