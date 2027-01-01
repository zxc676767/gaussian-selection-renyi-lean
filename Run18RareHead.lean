import Run18RareRow
import Run18FloorCompetitor

/-! For entropy below log 2 the distinguished atom in a minimizing
row can be chosen larger than 1/2, including the binary case. -/
noncomputable section
open Real Set Finset
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {h b c : ℝ} {i : Fin n}

theorem rare18_large (hp : Law p) (hb : 0 < b) (he : entropy (1+b) p = h) :
    ∃ i, exp (-h) ≤ p i := by
  have ha : 1 < 1+b := by linarith only [hb]
  have ht := (entropy_fiber_eq_power hp ha h).mp he
  rw [show (1-(1+b))*h = -h*b by ring] at ht
  by_contra! hn
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (support_pos hp)
  have hl (k : Fin n) : p k ^ (1+b) = p k*(p k)^b := by
    rw [add_comm,Real.rpow_add_one' (hp.1 k) (by positivity),mul_comm]
  have hs : (∑ k, p k ^ (1+b)) < ∑ k, p k*(exp (-h))^b := by
    apply sum_lt_sum
    · intro k _
      rw [hl]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow (hp.1 k) (hn k).le hb.le) (hp.1 k)
    refine ⟨j,mem_univ _,?_⟩
    rw [hl]
    exact mul_lt_mul_of_pos_left (rpow_lt_rpow (hp.1 j) (hn j) hb)
      (mem_positiveSupport.mp hj)
  rw [←sum_mul,hp.2,one_mul,Real.rpow_def_of_pos (exp_pos (-h)),log_exp] at hs
  exact hs.ne ht

theorem rare18_orient (hn : 1 < n) (hb : 0 < b) (hh : h < log 2)
    (he : entropy (1+b) p = h) (s : Floor18Atom p i c) :
    ∃ (j : Fin n) (v : ℝ), Floor18Atom p j v ∧ exp (-h) ≤ p j ∧ 1/2 < p j := by
  obtain ⟨j,hj⟩ := rare18_large s.law hb he
  have hl : 1/2 < p j := by
    apply lt_of_lt_of_le _ hj
    rw [exp_neg,one_div,inv_lt_inv₀ (by norm_num) (exp_pos _)]
    exact (lt_log_iff_exp_lt (by norm_num)).mp hh
  by_cases hji : j = i
  · subst j
    exact ⟨i,c,s,hj,hl⟩
  have hc := s.flat j hji
  have hm := (s.mass hn).2
  have hk : n-1 < 2 := by
    by_contra! ht
    have h2 : (2:ℝ) ≤ (↑(n-1 : ℕ):ℝ) := by exact_mod_cast ht
    linarith only [hm,hc,hl,s.pos i,mul_le_mul_of_nonneg_right h2 s.low.le]
  refine ⟨j,p i,⟨s.law,s.pos,s.pos i,?_⟩,hj,hl⟩
  intro k hkj
  have hu : k = i := by omega
  rw [hu]

end Selection
