import Inter11Chord14

noncomputable section
open Real Set Profiles
namespace Selection

variable {a b x z w K c d : ℝ}

theorem inter11_convex_omega14 : ConvexOn ℝ univ gaussianOmega := by
  have h : StrictMono (deriv gaussianOmega) := fun x y h =>
    neg_lt_neg_iff.mp (strong_w_strict h)
  exact (h.strictConvexOn_univ_of_deriv (continuous_iff_continuousAt.mpr
    fun t => (gaussianOmega_deriv _).continuousAt)).convexOn

theorem inter11_omega14
    (ha : (-1 ≤ x ∧ x ≤ 0 ∧ 0.8-0.73*x ≤ a) ∨
      (0 ≤ x ∧ x ≤ 0.5 ∧ 0.8-0.58*x ≤ a) ∨
      (0.5 ≤ x ∧ x ≤ 1 ∧ 0.51-0.444*(x-0.5) ≤ a) ∨ (0.5 ≤ x ∧ 0.51 ≤ a)) :
    gaussianOmega x ≤ a := by
  rcases ha with ⟨hl,hu,he⟩|⟨hl,hu,he⟩|⟨hl,hu,he⟩|⟨hl,he⟩
  · have h1 : 0 ≤ -x := by linarith only [hu]
    have h2 : 0 ≤ 1+x := by linarith only [hl]
    have hh := inter11_convex_omega14.2 (mem_univ (-1:ℝ)) (mem_univ (0:ℝ)) h1 h2 (by ring)
    simp only [smul_eq_mul,show -x * -1 + (1+x)*0 = x by ring] at hh
    linarith only [hh,he,hu,hl,mul_le_mul_of_nonneg_left moment_short_minus_one.le h1,
      mul_le_mul_of_nonneg_left strong_omega_zero.2.le h2]
  · have h1 : 0 ≤ 1-2*x := by linarith only [hu]
    have h2 : 0 ≤ 2*x := by linarith only [hl]
    have hh := inter11_convex_omega14.2 (mem_univ (0:ℝ)) (mem_univ (1/2:ℝ)) h1 h2 (by ring)
    simp only [smul_eq_mul,show (1-2*x)*0 + 2*x*(1/2) = x by ring] at hh
    linarith only [hh,he,hu,hl,mul_le_mul_of_nonneg_left strong_omega_zero.2.le h1,
      mul_le_mul_of_nonneg_left moment_short_half.le h2]
  · have h1 : 0 ≤ 2-2*x := by linarith only [hu]
    have h2 : 0 ≤ 2*x-1 := by linarith only [hl]
    have hh := inter11_convex_omega14.2 (mem_univ (1/2:ℝ)) (mem_univ (1:ℝ)) h1 h2 (by ring)
    simp only [smul_eq_mul,show (2-2*x)*(1/2) + (2*x-1)*1 = x by ring] at hh
    linarith only [hh,he,hu,hl,mul_le_mul_of_nonneg_left moment_short_half.le h1,
      mul_le_mul_of_nonneg_left moment_short_one.le h2]
  have hh := gaussianOmega_strictAnti.antitone (show 1/2 ≤ x by linarith only [hl])
  linarith only [hh,he,moment_short_half]

theorem inter11_left14 (ha : a ≤ 1.85) (he : K ≤ a+0.05)
    (hz : K ≤ millsL z) (hx : 0 ≤ x) (h : gaussianOmega (a-x) ≤ K-c-(a-x)) :
    c ≤ millsL z-millsL (z-x) := by
  rcases le_total z a with hu|hu
  · have hh := millsL_strict.monotone (sub_le_sub_right hu x)
    unfold millsL at hh hz ⊢
    linarith only [hh,h,hz]
  have hh := (inter11_left_omega (by norm_num : (1.5:ℝ) ≤ 1.85) le_rfl).1
  have hi := near_omega_inc hx (sub_le_sub_right hu x)
  dsimp only at hi
  rw [sub_add_cancel,sub_add_cancel] at hi
  unfold millsL at hh ⊢
  linarith only [hi,h,hh,he,gaussianOmega_strictAnti.antitone ha]

theorem inter11_right14 (hb : (b+K)*(b+2*K) ≤ 1)
    (hz : K ≤ gaussianOmega w) (hx : 0 ≤ x) (h : gaussianOmega (b+x) ≤ K-d) :
    d ≤ gaussianOmega w-gaussianOmega (w+x) := by
  rcases le_total b w with hu|hu
  · linarith only [h,hz,gaussianOmega_strictAnti.antitone (show b+x ≤ w+x by linarith only [hu])]
  have hh : K ≤ gaussianOmega b := by
    by_contra! hbad
    have h1 := millsQ_pos b
    have h2 := millsL_pos b
    have h3 := gaussianOmega_pos b
    have h4 : millsL b ≤ b+K := by unfold millsL;linarith only [hbad]
    have h5 : millsL b+gaussianOmega b ≤ b+2*K := by linarith only [hbad,h4]
    unfold millsQ millsV at h1
    linarith only [h1,hb,mul_le_mul h4 h5 (add_pos h2 h3).le (h2.le.trans h4)]
  have hi := near_omega_inc hx hu
  dsimp only at hi
  linarith only [hi,h,hh]

theorem inter11_node14 {s C : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hC : c+d+1/3 ≤ C*c*d) (ha : a ≤ 1.85) (he : K ≤ a+0.05)
    (hb : (b+K)*(b+2*K) ≤ 1)
    (hl1 : gaussianOmega (a-1) ≤ K-c-(a-1))
    (hl2 : gaussianOmega (a-2) ≤ K-1.5*c-(a-2))
    (hr1 : gaussianOmega (b+1) ≤ K-d)
    (hr2 : gaussianOmega (b+2) ≤ K-1.5*d)
    (hz : K ≤ millsL z) (hw : millsL z = gaussianOmega (z-s)) :
    1 ≤ C*(deriv (gaussianM (nearUniform 1) 0) s -
      (gaussianM (nearUniform 1) 0 s - millsL z)^2) := by
  have hf : Inter11Chords K c d := by
    intro u v h' e'
    exact ⟨inter11_left14 ha he h' (by norm_num) hl1,
      inter11_left14 ha he h' (by norm_num) hl2,
      inter11_right14 hb (h'.trans_eq e') (by norm_num) hr1,
      inter11_right14 hb (h'.trans_eq e') (by norm_num) hr2⟩
  exact short9_stein (fun r => inter11_14_stein_point hc hd hC hf s z r hz hw)

end Selection
