import Triad11Central

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {F D : ℝ → ℝ} {s δ ε : ℝ}

theorem triad11_shift_mvt (hd : ∀ t, HasDerivAt F (D t) t) :
    ∃ t, |t| ≤ |s| ∧ F s-F 0 = D t*s := by
  rcases lt_trichotomy (0:ℝ) s with h|h|h
  · obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope F D h
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    rw [sub_zero,eq_div_iff h.ne'] at e
    exact ⟨u,by rw [abs_of_pos hu.1,abs_of_pos h];exact hu.2.le,e.symm⟩
  · subst s
    exact ⟨0,le_rfl,by ring⟩
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope F D h
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  rw [eq_div_iff (sub_pos.mpr h).ne'] at e
  exact ⟨u,by rw [abs_of_neg hu.2,abs_of_neg h];exact neg_le_neg hu.1.le,
    by linarith only [e]⟩

theorem triad11_small_move (hd : ∀ t, HasDerivAt F (D t) t)
    (hs : |s| ≤ δ) (hb : ∀ t, |t| ≤ δ → |D t| ≤ ε) :
    |F s-F 0| ≤ ε*δ := by
  obtain ⟨t,ht,he⟩ := triad11_shift_mvt (s := s) hd
  have hp := hb t (ht.trans hs)
  rw [he,abs_mul]
  exact mul_le_mul hp hs (abs_nonneg _) ((abs_nonneg _).trans hp)

theorem triad11_E_local (hs : |s| ≤ 0.004) :
    |sharp10E s| ≤ 0.012 := by
  have hh (t) (ht : |t| ≤ 0.004) : |deriv sharp10E t| ≤ 4*(1/3) :=
    (triad11_center_pair.errors triad11_Dderiv triad11_Ederiv (ht.trans (by norm_num))).2
  have he := abs_le.mp (triad11_small_move triad11_Ederiv hs hh)
  obtain ⟨hl,hr⟩ := triad11_E_initial.1
  rw [abs_le]
  constructor <;> linarith only [hl,hr,he.1,he.2]

theorem triad11_D_local (hs : |s| ≤ 0.004) :
    sharp10D s ∈ Icc (0.24818:ℝ) 0.24828 := by
  have he := abs_le.mp (triad11_small_move triad11_Dderiv hs
    (fun _ h => triad11_E_local h))
  obtain ⟨hl,hr⟩ := sharp10_D_origin
  constructor <;> linarith only [hl,hr,he.1,he.2]

theorem triad11_local_center (hs : |s| ≤ 0.004) :
    0.7442 ≤ 6*s*sharp10E s+(3+9*s^2)*sharp10D s ∧
    6*s*sharp10E s+(3+9*s^2)*sharp10D s ≤ 0.7452 := by
  have hd := triad11_D_local hs
  have he := mul_le_mul hs (triad11_E_local hs) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at he
  have h1 := pow_le_pow_left₀ (abs_nonneg s) hs 2
  rw [sq_abs] at h1
  have h2 := mul_le_mul h1 hd.2 (by linarith only [hd.1]) (by positivity)
  have h3 := mul_nonneg (sq_nonneg s) (show 0 ≤ sharp10D s by linarith only [hd.1])
  constructor <;> linarith only [h2,h3,hd.1,hd.2,(abs_le.mp he).1,(abs_le.mp he).2]

end Selection
