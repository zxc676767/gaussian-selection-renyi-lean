import Quarter11Span
import Quarter11Compare
import Slide11Margin

noncomputable section
open Real Set SharpGap
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {z t y : ℝ}

def Quarter11Envelope (p v : Fin n → ℝ) (z : ℝ) :=
  ∀ t, 3 * gaussianOmega t ≤ deriv (fun x => log (gaussianK p v (z+x))) t

theorem quarter11_shift (he : Quarter11Envelope p v z) (h : t ≤ y) :
    Quarter11Envelope p v (z+t-y) := by
  intro s
  apply (he s).trans
  rw [(tilt_shift_log _ _ _ _).deriv,(tilt_shift_log _ _ _ _).deriv]
  apply Finset.sum_le_sum
  intro i _
  exact gaussianOmega_strictAnti.antitone (by linarith : z+t-y+s-v i ≤ z+s-v i)

theorem quarter11_dom (hp : Law p) (he : Quarter11Envelope p v z) (h : t ≤ y) :
    let J := fun s => gaussianJ p v (z+s)
    Quarter11Dom y (deriv J t/J t) (deriv (deriv J) t/J t) := by
  have h0 := momentZone_gaussian_tail hp v (z+t-y) y
  have hf := gaussianJ_differentiable hp v
  have hf' := gaussianJ_twice hp v
  have hh : Quarter11Dom y
      (deriv (fun s => gaussianJ p v (z+t-y+s)) y / gaussianJ p v (z+t-y+y))
      (deriv (deriv (fun s => gaussianJ p v (z+t-y+s))) y / gaussianJ p v (z+t-y+y)) :=
    ⟨h0.2.2,fun _ hu => zone_support_normalize h0.1
      (quarter11_gaussian hp gridRate_three (quarter11_shift he h) hu y)⟩
  dsimp only
  rw [slide11_translate hf hf',(tilt_translate hf z t).deriv]
  rwa [slide11_translate hf hf',(tilt_translate hf (z+t-y) y).deriv,sub_add_cancel] at hh

theorem quarter11_raw {J : ℝ → ℝ} {ρ : ℝ} (hJ : 0 < J t) (hp : 0 < deriv J t)
    (ht : t ∈ Icc (-3:ℝ) 3) (hr : -0.083*t ≤ ρ*(1-0.083*t^2/2))
    (h : quarter11Target ρ (deriv J t / J t) < deriv (deriv J) t / J t) :
    0 < tiltMargin J 0.25 0.083 t := by
  have hw : 0 < 1-0.083*t^2/2 := tilt_weight_pos (by norm_num) (by norm_num) ht
  unfold quarter11Target at h
  have e : deriv J t / J t * (750000 / 1000000 * (deriv J t / J t) + ρ) =
      (deriv J t * (750000 / 1000000 * deriv J t + ρ * J t)) / (J t)^2 := by
    field_simp
    ring
  rw [e,div_lt_iff₀ (sq_pos_of_pos hJ),sq,← mul_assoc,div_mul_cancel₀ _ hJ.ne'] at h
  unfold tiltMargin
  linarith only [mul_lt_mul_of_pos_right h hw,mul_le_mul_of_nonneg_right hr (mul_pos hJ hp).le]

theorem quarter11_margin (hp : Law p) (he : Quarter11Envelope p v z)
    (hs : Quarter11Span (-30000000) 30000000) (ht : t ∈ Ioo (-3:ℝ) 3) :
    0 < tiltMargin (fun s => gaussianJ p v (z+s)) 0.25 0.083 t := by
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨y,ρ,hy,hr,h⟩ := hs t ht'
    (by norm_num [slide11Value]; linarith [ht'.1])
    (by norm_num [slide11Value]; linarith [ht'.2])
  have hj := momentZone_gaussian_tail hp v z t
  exact quarter11_raw hj.1 hj.2.1 ht' hr (h _ _ (div_pos hj.2.1 hj.1) (quarter11_dom hp he hy))

theorem quarter11_mono {F : ℝ → ℝ} (hp : ∀ t, 0 < F t) (hd : Differentiable ℝ F)
    (hd2 : Differentiable ℝ (deriv F)) {z β : ℝ} (hb : 0.25 ≤ β)
    (hm : ∀ t ∈ Ioo (-3:ℝ) 3, 0 < tiltMargin (fun u => F (z+u)) 0.25 0.083 t) :
    StrictMonoOn (fun t => deriv (fun x => F x ^ β) (z+t) / (1-0.083*t^2/2))
      (Icc (-3:ℝ) 3) := by
  let J := fun t => F (z+t)
  have hJ : Differentiable ℝ J := fun t => (tilt_translate hd z t).differentiableAt
  have h2 : Differentiable ℝ (deriv J) := by
    rw [show deriv J = fun t => deriv F (z+t) from funext fun t => (tilt_translate hd z t).deriv]
    exact fun t => (tilt_translate hd2 z t).differentiableAt
  have hY : Differentiable ℝ (fun t => F t ^ β) :=
    fun t => ((hd t).hasDerivAt.rpow_const (Or.inl (hp _).ne')).differentiableAt
  have hb' : 0 < β := by linarith
  have he (t : ℝ) : deriv (fun x => F x ^ β) (z+t) = deriv (fun x => J x ^ β) t :=
    (tilt_translate hY z t).deriv.symm
  simp_rw [he]
  have hw (t : ℝ) (ht : t ∈ Icc (-3:ℝ) 3) : 0 < 1-0.083*t^2/2 :=
    tilt_weight_pos (by norm_num) (by norm_num) ht
  apply tilt_margin_ratio (J := J) (fun _ => hp _) hJ h2 hb' hw
  intro t ht
  have h : 0 < tiltMargin J 0.25 0.083 t := hm t ht
  unfold tiltMargin at h ⊢
  linarith only [h,mul_nonneg (mul_nonneg (sub_nonneg.mpr hb)
    (sq_nonneg (deriv J t))) (hw t (Ioo_subset_Icc_self ht)).le]

end Selection

