import D17Real

noncomputable section
open Real Set
namespace Selection

theorem d17_at_sq (v : Fin 3 → ℝ) (i : Fin 3) :
    (deriv (gaussianJ triadLaw v) (v i))^2 ≤ gaussianJ triadLaw v (v i) := by
  have h (j k : Fin 3) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) :
      (deriv (gaussianJ triadLaw v) (v i))^2 ≤ gaussianJ triadLaw v (v i) := by
    rw [d17_deriv v h1 h2 h3,d17_j v h1 h2 h3]
    exact d17_cauchy _ _
  fin_cases i
  · exact h 1 2 (by decide) (by decide) (by decide)
  · exact h 0 2 (by decide) (by decide) (by decide)
  exact h 0 1 (by decide) (by decide) (by decide)

theorem d17_top (v : Fin 3 → ℝ) {i : Fin 3} (hi : ∀ k, v k ≤ v i) :
    gaussianM triadLaw v (-(v i)) ≤ 2 := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
    (gaussianJ_strictMono triadLaw_prob v).monotone (hi k))
  rw [d17_total,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  norm_num at hh
  have hp := gaussianJ_pos triadLaw_prob v (v i)
  rw [gaussianM,neg_neg,div_le_iff₀ hp]
  have he : gaussianJ triadLaw v (v i) ≤ (2*gaussianJ triadLaw v (v i))^2 := by
    nlinarith only [hp,hh,mul_le_mul_of_nonneg_left hh hp.le]
  exact le_of_sq_le_sq ((d17_at_sq v i).trans he) (by positivity)

theorem d17_ratio {a b : ℝ} (ha : |a| < 8) (hb : |b| < 8) :
    d17g a b ≤ 10*tri8Prob a b := by
  let v : Fin 3 → ℝ := ![0,-a,-b]
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hi := fun k => hmax k (Finset.mem_univ _)
  have hd : v i ≤ 8 := by
    fin_cases i
    · exact (by norm_num : (0:ℝ) ≤ 8)
    · exact (show -a ≤ 8 by linarith only [(abs_lt.mp ha).1])
    exact (show -b ≤ 8 by linarith only [(abs_lt.mp hb).1])
  have h₀ : v 0 = 0 := rfl
  have hm := (gaussianM_difference triadLaw_prob v).antitone (neg_le_neg (hi 0))
  have hp : gaussianM triadLaw v (-(v 0)) ≤ 10 := by
    linarith only [hm,h₀,hd,d17_top v hi]
  rw [gaussianM,neg_neg,div_le_iff₀ (gaussianJ_pos triadLaw_prob v _),
    d17_deriv v (j := 1) (k := 2) (by decide) (by decide) (by decide),
    d17_j v (j := 1) (k := 2) (by decide) (by decide) (by decide),
    show v 0-v 1 = a by change (0:ℝ)- -a = a; ring,
    show v 0-v 2 = b by change (0:ℝ)- -b = b; ring] at hp
  exact hp

theorem d17_simplex (a b : ℝ) :
    tri8Prob a b + tri8Prob (-a) (b-a) + tri8Prob (-b) (a-b) = 1 := by
  let v : Fin 3 → ℝ := ![0,-a,-b]
  have h := d17_total v
  rw [Fin.sum_univ_three,
    d17_j v (j := 1) (k := 2) (by decide) (by decide) (by decide),
    d17_j v (j := 0) (k := 2) (by decide) (by decide) (by decide),
    d17_j v (j := 0) (k := 1) (by decide) (by decide) (by decide)] at h
  change tri8Prob (0- -a) (0- -b) + tri8Prob (-a-0) (-a- -b) +
    tri8Prob (-b-0) (-b- -a) = 1 at h
  simpa only [zero_sub,
    neg_neg,sub_zero,show -a - -b = b-a by ring,show -b - -a = a-b by ring] using h

end Selection