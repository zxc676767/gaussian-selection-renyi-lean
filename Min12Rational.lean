import Min12Restriction

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {x y p q β d : ℝ}

theorem min12_rat_left {s a : ℝ} {F : ℝ → ℝ}
    (ha : a < s) (hc : ContinuousAt F s) (hs : 0 < F s) :
    ∃ r : ℚ, a < (r:ℝ) ∧ (r:ℝ) < s ∧ 0 < F r := by
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (hc (Ioi_mem_nhds hs))
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (max_lt ha (sub_lt_self s hδ))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hr
  refine ⟨r,h1,hr',h ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hr')]
  linarith only [h2]

theorem min12_rat_div {r : ℚ} (hr : 0 < (r:ℝ)) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (r:ℝ) = (m:ℝ)/n := by
  have hd : 0 < r.den := r.den_pos
  have hu : 0 < (r.num:ℝ) := by
    rw [Rat.cast_def,lt_div_iff₀ (by positivity)] at hr
    simpa only [zero_mul] using hr
  have hp : 0 < r.num := by exact_mod_cast hu
  refine ⟨r.num.toNat,r.den,by omega,hd,?_⟩
  rw [Rat.cast_def,← Int.cast_natCast r.num.toNat,Int.toNat_of_nonneg hp.le]

theorem min12_signal_strict (hp : 0 < p) (hx : 0 < x) (hy : 0 < y)
    (hd : 0 < d) (hb : d < β) (hz : min12Signal x y p q β = 0) :
    min12Signal x y p q d < 0 := by
  have hb' := hd.trans hb
  have ht : 0 < d/β := div_pos hd hb'
  have ht' : 0 < 1-d/β := sub_pos.mpr ((div_lt_one hb').mpr hb)
  have hh := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (β*(-q)))
    ht'.le ht.le (sub_add_cancel _ _)
  simp only [smul_eq_mul,mul_zero,zero_add,←mul_assoc,div_mul_cancel₀ d hb'.ne',exp_zero] at hh
  unfold min12Signal at hz ⊢
  linarith only [congrArg ((d/β)*·) hz,mul_le_mul_of_nonneg_left hh hx.le,
    mul_lt_mul_of_pos_left (min12_secant hp hd hb) hy]

theorem min12_surplus_cont {a b c : ℝ} (ha : b < a) (hb : 0 < b) (hd : 0 < d) :
    ContinuousAt (min12Surplus a b c x y) d := by
  have hh := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hd (log_pos ((one_lt_div hb).mpr ha))))
  unfold min12Surplus min12Loss min12Lambda
  fun_prop (disch := exact hh.ne')

end Selection
