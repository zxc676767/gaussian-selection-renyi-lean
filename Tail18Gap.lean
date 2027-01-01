import Tail18Log

/-! Each excluded interval has length at most 4 exp(-1/(25b))/(bn),
strictly smaller than the length of its own entropy band. -/
noncomputable section
open Real Set
namespace Selection

variable {n j : ℕ} {a b u v : ℝ}

theorem tail18_loss (ha : 1 < a) (hu : a ≤ 2) (hv : 0 ≤ v)
    (hle : v ≤ u) (hh : u ≤ 1/2) :
    -(a/(a-1)*log (1-v)) ≤ 4*u/(a-1) := by
  have hb := sub_pos.mpr ha
  have hu' := hv.trans hle
  have hpos : 0 < 1-v := by linarith only [hle,hh]
  have hlog : -log (1-v) ≤ 2*u := by
    rw [← log_inv]
    refine (log_le_sub_one_of_pos (inv_pos.mpr hpos)).trans ?_
    rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ hpos]
    linarith only [hle,mul_le_mul_of_nonneg_left (hle.trans hh) hu']
  rw [← mul_neg]
  have he := mul_le_mul_of_nonneg_left hlog (div_pos (zero_lt_one.trans ha) hb).le
  refine he.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right hu hu']) hb.le

theorem tail18_spacing (hj : 0 < j) (hn : j < n) (hb : 0 < b) (hu : b ≤ 1/400) :
    log j + tail18Gap n b < log ((j:ℝ)+1) := by
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have hn' : (j:ℝ)+1 ≤ n := by exact_mod_cast (show j+1 ≤ n from hn)
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (hj.trans hn)
  have hs : tail18Gap n b < 1/(n:ℝ) := by
    rw [tail18Gap,← div_div,div_lt_div_iff_of_pos_right hn0,div_lt_one hb]
    exact (tail18_radius hb hu).2
  have hle := one_div_le_one_div_of_le (show 0 < (j:ℝ)+1 by positivity) hn'
  have hlog := log_le_sub_one_of_pos (div_pos hj' (show 0 < (j:ℝ)+1 by positivity))
  rw [log_div hj'.ne' (by positivity : (j:ℝ)+1 ≠ 0)] at hlog
  have he : (j:ℝ)/(j+1)-1 = -(1/((j:ℝ)+1)) := by field_simp
  linarith only [hlog,he,hs,hle]

theorem tail18_exponential (hj : 0 < j) (hn : j < n) (ha : 1 < a)
    (hs : (a-1)*(1+log n) ≤ 1/400) :
    tail18Level j (n-j) a (exp (-tail18Depth n (a-1))) <
      log j + tail18Gap n (a-1) ∧
    log j + tail18Gap n (a-1) < log ((j:ℝ)+1) := by
  have hb := sub_pos.mpr ha
  have hn' : 1 < n := by omega
  have hl : 0 < n-j := by omega
  have he : j+(n-j) = n := by omega
  obtain ⟨hu,_,heq,hd⟩ := tail18_log_scale hn' hb hs
  have hsm : (n:ℝ)*exp (-tail18Depth n (a-1)) < 1 := by linarith only [hd]
  have hm := tail18_bound hj hl ha (exp_pos (-tail18Depth n (a-1)))
    (by rw [← Nat.cast_add,he];exact hsm)
  refine ⟨hm.trans_le ?_,tail18_spacing hj hn hb hu⟩
  have hle := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le n j) : ((n-j:ℕ):ℝ) ≤ n)
    (exp_pos (-tail18Depth n (a-1))).le
  have he' := tail18_loss ha (by linarith only [hu]) (by positivity) hle hd.le
  rw [heq] at he'
  have hq : 4*(tail18Radius (a-1)/n)/(a-1) = tail18Gap n (a-1) := by
    rw [← mul_div_assoc,div_div,mul_comm (n:ℝ) (a-1),tail18Gap]
  linarith only [he',hq]

end Selection

