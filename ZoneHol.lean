import RingBox

/-! Bounds for exact, real-valued restrictions of holomorphic functions
on the closed rectangle of the outer interpolation. -/
noncomputable section
open Complex Set
namespace Selection

def ZoneHol (f : ℝ → ℝ) (A : ℝ) : Prop :=
  ∃ H : ℂ → ℂ, (∀ z, ringRect (-3) 3 (3/2) z → DifferentiableAt ℂ H z ∧ ‖H z‖ ≤ A) ∧
    ∀ t ∈ Icc (-3:ℝ) 3, H t = f t

variable {f g : ℝ → ℝ} {A B : ℝ}

theorem ZoneHol.ring (h : ZoneHol f A) (ha : A ≤ 10^40) : ZoneRing f := by
  obtain ⟨F,hF,hf⟩ := h
  apply RingExtension.zone
  exact ⟨F,fun z hz => ⟨(hF z hz).1,(hF z hz).2.trans ha⟩,fun t ht => by rw [hf t ht,ofReal_re]⟩

theorem ZoneHol.add (hf : ZoneHol f A) (hg : ZoneHol g B) :
    ZoneHol (fun t => f t + g t) (A+B) := by
  obtain ⟨F,hd,he⟩ := hf
  obtain ⟨G,hg,hh⟩ := hg
  refine ⟨fun z => F z + G z,fun z hz => ⟨(hd z hz).1.add (hg z hz).1,
    (norm_add_le _ _).trans (add_le_add (hd z hz).2 (hg z hz).2)⟩,?_⟩
  intro t ht
  simp only [he t ht,hh t ht,ofReal_add]

theorem ZoneHol.sub (hf : ZoneHol f A) (hg : ZoneHol g B) :
    ZoneHol (fun t => f t - g t) (A+B) := by
  obtain ⟨F,hd,he⟩ := hf
  obtain ⟨G,hg,hh⟩ := hg
  refine ⟨fun z => F z - G z,fun z hz => ⟨(hd z hz).1.sub (hg z hz).1,
    (norm_sub_le _ _).trans (add_le_add (hd z hz).2 (hg z hz).2)⟩,?_⟩
  intro t ht
  simp only [he t ht,hh t ht,ofReal_sub]

theorem ZoneHol.mul (hf : ZoneHol f A) (hg : ZoneHol g B) :
    ZoneHol (fun t => f t*g t) (A*B) := by
  obtain ⟨F,hd,he⟩ := hf
  obtain ⟨G,hg,hh⟩ := hg
  refine ⟨fun z => F z * G z,fun z hz => ⟨(hd z hz).1.mul (hg z hz).1,?_⟩,?_⟩
  · rw [norm_mul]
    exact mul_le_mul (hd z hz).2 (hg z hz).2 (norm_nonneg _) ((norm_nonneg _).trans (hd z hz).2)
  intro t ht
  simp only [he t ht,hh t ht,ofReal_mul]

theorem ZoneHol.sq (hf : ZoneHol f A) : ZoneHol (fun t => f t^2) (A*A) := by
  simpa only [pow_two] using hf.mul hf

theorem zone_hol_const (a : ℝ) : ZoneHol (fun _ => a) |a| := by
  exact ⟨fun _ => a,fun _ _ => ⟨differentiableAt_const _,by simp⟩,fun _ _ => rfl⟩

theorem zone_outer_rect {z : ℂ} (h : ringRect (-3) 3 (3/2) z) :
    |z.re| ≤ 13/4 ∧ |z.im| ≤ 5/4 := by
  unfold ringRect at h
  norm_num [div_eq_mul_inv] at h ⊢
  exact h

theorem zone_hol_coord : ZoneHol (fun y => y) 5 := by
  refine ⟨id,fun z hz => ⟨differentiableAt_id,?_⟩,fun _ _ => rfl⟩
  obtain ⟨hl,hr⟩ := zone_outer_rect hz
  change ‖z‖ ≤ 5
  have he : ‖z‖ ≤ |z.re| + |z.im| := by
    conv_lhs => rw [← re_add_im z]
    refine (norm_add_le _ _).trans ?_
    simp
  linarith

theorem zone_hol_exp : ZoneHol (fun y => Real.exp (-10*y)) (3^33) := by
  refine ⟨fun z => exp (-10*z),?_,?_⟩
  · intro z hz
    refine ⟨by fun_prop,?_⟩
    have hh := (abs_le.mp (zone_outer_rect hz).1).1
    have he := pow_le_pow_left₀ (Real.exp_pos 1).le
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 33
    rw [← Real.exp_nat_mul] at he
    rw [norm_eq_abs,abs_exp]
    refine (Real.exp_le_exp.mpr ?_).trans he
    simp [mul_re]
    linarith
  intro t _
  simp

end Selection
