import Slide11Span
import ZoneAll

noncomputable section
open Real Set SharpGap
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {z t y : ℝ}

def Slide11Envelope (p v : Fin n → ℝ) (z : ℝ) :=
  ∀ t, tiltEnv t * gaussianOmega t ≤ deriv (fun x => log (gaussianK p v (z+x))) t

theorem slide11_shift (he : Slide11Envelope p v z) (h : t ≤ y) :
    Slide11Envelope p v (z+t-y) := by
  intro s
  apply (he s).trans
  rw [(tilt_shift_log _ _ _ _).deriv,(tilt_shift_log _ _ _ _).deriv]
  apply Finset.sum_le_sum
  intro i _
  exact gaussianOmega_strictAnti.antitone (by linarith : z+t-y+s-v i ≤ z+s-v i)

theorem slide11_translate {F : ℝ → ℝ} (hd : Differentiable ℝ F)
    (hf : Differentiable ℝ (deriv F)) (z t : ℝ) :
    deriv (deriv (fun u => F (z+u))) t = deriv (deriv F) (z+t) := by
  rw [show deriv (fun u => F (z+u)) = fun u => deriv F (z+u) from
    funext fun u => (tilt_translate hd z u).deriv]
  exact (tilt_translate hf z t).deriv

theorem slide11_dom (hp : Law p) (he : Slide11Envelope p v z) (h : t ≤ y) :
    let J := fun s => gaussianJ p v (z+s)
    Slide11Dom y (deriv J t/J t) (deriv (deriv J) t/J t) := by
  have h0 := momentZone_gaussian_tail hp v (z+t-y) y
  have hf := gaussianJ_differentiable hp v
  have hf' := gaussianJ_twice hp v
  have hh : Slide11Dom y
      (deriv (fun s => gaussianJ p v (z+t-y+s)) y / gaussianJ p v (z+t-y+y))
      (deriv (deriv (fun s => gaussianJ p v (z+t-y+s))) y / gaussianJ p v (z+t-y+y)) :=
    ⟨h0.2.2,fun _ hu => zone_support_normalize h0.1
      (momentZone_gaussian hp gridRate_valid (slide11_shift he h) hu y)⟩
  dsimp only
  rw [slide11_translate hf hf',(tilt_translate hf z t).deriv]
  rwa [slide11_translate hf hf',(tilt_translate hf (z+t-y) y).deriv,sub_add_cancel] at hh

theorem slide11_raw {J : ℝ → ℝ} {ρ : ℝ} (hJ : 0 < J t) (hp : 0 < deriv J t)
    (ht : t ∈ Icc (-3:ℝ) 3) (hr : -0.091*t ≤ ρ*(1-0.091*t^2/2))
    (h : slide11Target ρ (deriv J t / J t) < deriv (deriv J) t / J t) :
    0 < tiltMargin J 0.23 0.091 t := by
  have hw : 0 < 1-0.091*t^2/2 := tilt_weight_pos (by norm_num) (by norm_num) ht
  unfold slide11Target at h
  have e : deriv J t / J t * (770000 / 1000000 * (deriv J t / J t) + ρ) =
      (deriv J t * (770000 / 1000000 * deriv J t + ρ * J t)) / (J t)^2 := by
    field_simp
    ring
  rw [e,div_lt_iff₀ (sq_pos_of_pos hJ),sq,← mul_assoc,div_mul_cancel₀ _ hJ.ne'] at h
  unfold tiltMargin
  linarith only [mul_lt_mul_of_pos_right h hw,mul_le_mul_of_nonneg_right hr (mul_pos hJ hp).le]

theorem slide11_margin (hp : Law p) (he : Slide11Envelope p v z)
    (hs : Slide11Span (-30000000) 30000000) (ht : t ∈ Ioo (-3:ℝ) 3) :
    0 < tiltMargin (fun s => gaussianJ p v (z+s)) 0.23 0.091 t := by
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨y,ρ,hy,hr,h⟩ := hs t ht'
    (by norm_num [slide11Value]; linarith [ht'.1])
    (by norm_num [slide11Value]; linarith [ht'.2])
  have hj := momentZone_gaussian_tail hp v z t
  exact slide11_raw hj.1 hj.2.1 ht' hr (h _ _ (div_pos hj.2.1 hj.1) (slide11_dom hp he hy))

end Selection
