import Run18SpreadTest

/-! A rational improvement of the sufficient order bound. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q v : Fin n → ℝ} {i j k w : Fin n}
  {a h b E x z r u s t c d : ℝ}

theorem spread18_third : min12J (2/3) < 10/7 := by
  have he : exp (2/3)^3 = exp 1*exp 1 := by
    rw [pow_succ,sq,← exp_add,← exp_add,← exp_add]
    norm_num
  have ht : exp 1*exp 1 < (27183/10000:ℝ)^2 := by
    rw [sq]
    exact mul_self_lt_mul_self (exp_pos _).le (by linarith only [exp_one_lt_d9])
  have h : exp (2/3) < 41/21 := by
    by_contra! h
    have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 41/21) h 3
    rw [he] at hu
    norm_num at ht hu
    linarith only [hu,ht]
  rw [min12J]
  linarith only [h]

theorem spread18_constant (ha : 1 < a) (hu : 30 ≤ u)
    (hb : (a-1)*u ≤ 2/3) (he : 0 < E) (he' : E ≤ 1/10) :
    a-1 ≤ 1/37 ∧ a*(1+2*E)*min12J ((a-1)*u) < 2*(1-E) := by
  have hp := sub_pos.mpr ha
  have hm := mul_le_mul_of_nonneg_left hu hp.le
  have hl : a ≤ 46/45 := by linarith only [hb,hm]
  have ht := mul_pos hp (show 0 < u by linarith only [hu])
  have hg := (bandtest18_growth.monotoneOn ht (show 0 < (2:ℝ)/3 by norm_num) hb).trans_lt
    spread18_third
  have h0 := zero_lt_one.trans ha
  have h1 : 1+2*E ≤ 6/5 := by linarith only [he']
  have h2 := mul_le_mul hl h1 (by positivity) (by norm_num)
  have h3 := mul_le_mul h2 hg.le (bandtest18_positive ht).le (by norm_num)
  exact ⟨by linarith only [hl],by linarith only [h3,he']⟩

end Selection
