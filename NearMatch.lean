import NearAnchor

/-! Existence of the one-factor comparison with exactly matching score.
No crossing or smoothness assumptions are imposed on the product. -/
noncomputable section
open Real MeasureTheory Set
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x : ℝ}

theorem near_base_favored (hp : Law p) (ht : ∃ i, 0 < p i ∧ v i = 0)
    (x : ℝ) : gaussianM (nearUniform 1) 0 x ≤ gaussianM p v x := by
  obtain ⟨i,hi,hv⟩ := ht
  let u := nearUniform 1
  have hu : Law u := nearUniform_law (by decide)
  let D := fun t => ∏ j ∈ (positiveSupport p).erase i, gaussianPhi (t-x-v j)
  have hmono : Monotone D := by
    intro a b hab
    exact Finset.prod_le_prod (fun _ _ => (gaussianPhi_pos _).le)
      (fun j _ => gaussianPhi_mono (by linarith))
  have hK (t : ℝ) : gaussianK p v (t-x) = gaussianPhi (t-x)*D t := by
    rw [gaussianK,← Finset.mul_prod_erase _ _ (mem_positiveSupport.mpr hi),hv,sub_zero]
  have hD (a b : ℝ) (hab : a ≤ b) :
      nearDensity u 0 x b * nearDensity p v x a ≤ nearDensity u 0 x a * nearDensity p v x b := by
    have eq (t : ℝ) : nearDensity p v x t =
        nearDensity u 0 x t * D t * (gaussianJ u 0 (-x)/gaussianJ p v (-x)) := by
      have h := gaussianJ_pos hu 0 (-x)
      have h' := gaussianJ_pos hp v (-x)
      unfold nearDensity
      rw [hK,show gaussianK u 0 (t-x) = gaussianPhi (t-x) from nearUniform_one _]
      field_simp
      ring
    have hpos (t : ℝ) : 0 < nearDensity u 0 x t :=
      div_pos (mul_pos (long_K_pos _ _ _) (gaussianOmega_pos _)) (gaussianJ_pos hu _ _)
    rw [eq a,eq b]
    have hd : D a ≤ D b := hmono hab
    linarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg
      (mul_pos (hpos a) (hpos b)).le (div_pos (gaussianJ_pos hu 0 (-x))
        (gaussianJ_pos hp v (-x))).le)]
  obtain ⟨ha,ea⟩ := near_first hu 0 x
  obtain ⟨hb,eb⟩ := near_mass hu 0 x
  obtain ⟨hc,ec⟩ := near_first hp v x
  obtain ⟨hd,ed⟩ := near_mass hp v x
  have h := momentZone_symm ha hb hc hd (by
    intro a b hab
    linarith only [mul_nonneg (sub_nonneg.mpr (hD a b hab))
      (sub_nonneg.mpr (millsL_strict.monotone hab))])
  rw [ea,eb,ec,ed,mul_one,one_mul] at h
  exact h

theorem near_match (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0) (hk : 0 < k)
    (h0 : gaussianM (nearUniform k) 0 x ≤ gaussianM p v x) :
    ∃ y : ℝ, x ≤ y ∧ y ≤ 2 * gaussianM p v x ∧
      gaussianM (nearUniform k) 0 y = gaussianM p v x ∧
      deriv (gaussianM (nearUniform k) 0) y ≤ deriv (gaussianM p v) x := by
  have hu := nearUniform_law hk
  let i : Fin k := ⟨0,hk⟩
  have hlow (s : ℝ) : s/2 ≤ gaussianM (nearUniform k) 0 s := by
    simpa only [Pi.zero_apply,zero_sub,neg_neg,gaussianM] using
      gaussianJ_slope hu (nearUniform_pos hk i) 0 (-s)
  have hle : x ≤ 2 * gaussianM p v x := by linarith only [h0,hlow x]
  have hhi : gaussianM p v x ≤ gaussianM (nearUniform k) 0 (2 * gaussianM p v x) := by
    linarith only [hlow (2 * gaussianM p v x)]
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hle
    (gaussianM_continuous hu 0).continuousOn (show gaussianM p v x ∈ Icc _ _ from ⟨h0,hhi⟩)
  exact ⟨y,hy.1,hy.2,he,near_anchor hp hv hk hy.1 he.symm⟩

theorem near_match_one (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (x : ℝ) :
    ∃ y : ℝ, x ≤ y ∧ y ≤ 2 * gaussianM p v x ∧
      gaussianM (nearUniform 1) 0 y = gaussianM p v x ∧
      deriv (gaussianM (nearUniform 1) 0) y ≤ deriv (gaussianM p v) x :=
  near_match hp hv (show 0 < 1 by decide) (near_base_favored hp ht x)


def nearF (s : ℝ) := nearDensity (nearUniform 1) 0 s

def nearMixKernel (t : ℝ) := gaussianPhi t * gaussianOmega t

theorem nearF_pos (s t : ℝ) : 0 < nearF s t :=
  div_pos (mul_pos (long_K_pos _ _ _) (gaussianOmega_pos _))
    (gaussianJ_pos (nearUniform_law (show 0 < 1 by decide)) 0 _)

theorem nearF_deriv (s t : ℝ) : HasDerivAt (nearF s)
    (nearF s t * (gaussianOmega (t-s) - millsL t)) t := by
  have he : nearF s = fun t =>
      gaussianPhi (t-s)*gaussianOmega t / gaussianJ (nearUniform 1) 0 (-s) := by
    ext u
    rw [nearF,nearDensity,nearUniform_one]
  rw [he]
  convert ((((gaussianPhi_deriv (t-s)).comp t ((hasDerivAt_id' t).sub_const s)).mul
    (gaussianOmega_deriv t)).div_const (gaussianJ (nearUniform 1) 0 (-s))) using 1
  rw [← gaussianPhi_mul_omega,Function.comp_apply]
  unfold millsL
  ring

theorem nearMix_identity :
    deriv (gaussianJ (nearUniform 1) 0) = momentZoneJ nearMixKernel := by
  ext y
  rw [gaussianJ_deriv_sum (nearUniform_law (show 0 < 1 by decide)) 0 y,momentZoneJ]
  have hs : positiveSupport (nearUniform 1) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr (fun i => mem_positiveSupport.mpr (nearUniform_pos (by decide) i))
  apply integral_congr_ae
  filter_upwards with t
  simp only [nearUniform_one,gaussianReverseSum,hs,Pi.zero_apply,sub_zero,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,one_smul,nearMixKernel]
  ring

theorem nearMix_kernel : MomentZoneKernel nearMixKernel := by
  have h1 : Continuous gaussianPhi :=
    continuous_iff_continuousAt.mpr fun t => (gaussianPhi_deriv t).continuousAt
  have h2 : Continuous gaussianOmega :=
    continuous_iff_continuousAt.mpr fun t => (gaussianOmega_deriv t).continuousAt
  refine ⟨(h1.mul h2).measurable,fun t => mul_pos (gaussianPhi_pos t) (gaussianOmega_pos t),?_⟩
  intro y
  have h := gaussianJ_deriv_pos (nearUniform_law (show 0 < 1 by decide)) 0 y
  rw [nearMix_identity] at h
  exact Integrable.of_integral_ne_zero h.ne'

theorem nearMix_moments (s : ℝ) :
    Integrable (fun t => nearF s t * gaussianOmega (t-s)) ∧
    (∫ t, nearF s t * gaussianOmega (t-s)) = gaussianM (nearUniform 1) 0 s ∧
    Integrable (fun t => nearF s t * gaussianOmega (t-s) * millsL t) ∧
    (∫ t, nearF s t * gaussianOmega (t-s) * millsL t) = nearSecond (nearUniform 1) 0 s := by
  let d := gaussianJ (nearUniform 1) 0 (-s)
  have hf (f : ℝ → ℝ)
      (hi : Integrable (fun t => nearMixKernel t * (gaussianOmega (t- -s) * f (t- -s)))) :
      Integrable (fun t => nearF s t * gaussianOmega (t-s) * f t) ∧
        (∫ t, nearF s t * gaussianOmega (t-s) * f t) =
          (∫ t, nearMixKernel t * (gaussianOmega (t- -s) * f (t- -s))) / d := by
    let H := fun t => nearMixKernel t * (gaussianOmega (t- -s) * f (t- -s))
    have he : (fun t => nearF s t * gaussianOmega (t-s) * f t) =
        fun t => H (t+ -s) / d := by
      ext t
      unfold H d nearF nearDensity nearMixKernel
      rw [nearUniform_one,add_sub_cancel_right,← sub_eq_add_neg]
      ring
    rw [he]
    refine ⟨(hi.comp_add_right (-s)).div_const _,?_⟩
    rw [integral_div, integral_add_right_eq_self H]
  have ha := hf (fun _ => 1) (by simpa only [mul_one] using nearMix_kernel.2.2 (-s))
  simp only [mul_one] at ha
  obtain ⟨hi,hd⟩ := momentZone_first nearMix_kernel (-s)
  have hb := hf millsL hi
  rw [← hd.deriv] at hb
  rw [gaussianM,nearSecond,nearMix_identity]
  exact ⟨ha.1,ha.2,hb⟩

def nearProduct (s l t : ℝ) := (millsL t-l)*(l-gaussianOmega (t-s))

theorem near_covariance (s l : ℝ) :
    Integrable (fun t => nearF s t * nearProduct s l t) ∧
    (∫ t, nearF s t * nearProduct s l t) ≤ deriv (gaussianM (nearUniform 1) 0) s := by
  have hp := nearUniform_law (show 0 < 1 by decide)
  obtain ⟨h0,e0⟩ := near_mass hp 0 s
  obtain ⟨h1,e1⟩ := near_first hp 0 s
  obtain ⟨h2,e2,h3,e3⟩ := nearMix_moments s
  unfold nearF at h2 e2 h3 e3 ⊢
  let f := nearDensity (nearUniform 1) 0 s
  have he : (fun t => f t * nearProduct s l t) =
      fun t => (f t * millsL t)*l + (f t * gaussianOmega (t-s))*l -
        f t*l^2 - f t * gaussianOmega (t-s) * millsL t := by
    ext t
    unfold nearProduct
    ring
  unfold f at he
  rw [he]
  have h4 := (h1.mul_const l).add'' (h2.mul_const l)
  have h5 := h4.sub' (h0.mul_const (l^2))
  refine ⟨h5.sub' h3,?_⟩
  rw [integral_sub h5 h3,integral_sub h4 (h0.mul_const (l^2)),
    integral_add (h1.mul_const l) (h2.mul_const l),
    integral_mul_right,integral_mul_right,integral_mul_right,
    e0,e1,e2,e3,nearSecond_eq hp]
  linarith only [sq_nonneg (gaussianM (nearUniform 1) 0 s - l)]

end Selection
