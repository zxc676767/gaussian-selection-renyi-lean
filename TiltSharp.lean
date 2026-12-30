import TiltWeighted
import TiltMargin
import TiltOffsets
import CompactFinish

/-! Reduction of the bounded four-or-more-label case to one polynomial
moment inequality at a fixed rational power. -/
noncomputable section
open Real Set SharpGap
namespace Selection

theorem tilt_translate {F : ℝ → ℝ} (hd : Differentiable ℝ F) (z t : ℝ) :
    HasDerivAt (fun s => F (z+s)) (deriv F (z+t)) t := by
  simpa only [Function.comp_def, mul_one] using
    (hd (z+t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_add z)

theorem tilt_translate_divided {F : ℝ → ℝ} (hd : Differentiable ℝ F) (z a b : ℝ) :
    divided (fun t => F (z+t)) (a-z) (b-z) = divided F a b := by
  have he : b-z = a-z ↔ b = a := by constructor <;> intro h <;> linarith
  simp only [divided,he,(tilt_translate hd z (b-z)).deriv,
    show z+(a-z) = a by ring,show z+(b-z) = b by ring,show a-z-(b-z) = a-b by ring]

theorem tilt_margin_secant {F : ℝ → ℝ} (hp : ∀ t, 0 < F t)
    (hd : Differentiable ℝ F) (hd2 : Differentiable ℝ (deriv F))
    {a b c z β κ : ℝ} (hb : 0 < β) (hk : 0 ≤ κ) (hu : κ < 2/9)
    (hcb : c ≤ b) (hba : b ≤ a) (hca : c < a)
    (ha : a-z ≤ 3) (hc : -3 ≤ c-z) (hz : a+b+c = 3*z)
    (h : ∀ t ∈ Ioo (-3:ℝ) 3, 0 < tiltMargin (fun y => F (z+y)) β κ t) :
    0 < divided (fun t => F t ^ β) a b - divided (fun t => F t ^ β) b c := by
  let J := fun t => F (z+t)
  have hJ : Differentiable ℝ J := fun t => (tilt_translate hd z t).differentiableAt
  have h2 : Differentiable ℝ (deriv J) := by
    rw [show deriv J = fun t => deriv F (z+t) from funext fun t => (tilt_translate hd z t).deriv]
    exact fun t => (tilt_translate hd2 z t).differentiableAt
  have hY : Differentiable ℝ (fun t => F t ^ β) :=
    fun t => ((hd t).hasDerivAt.rpow_const (Or.inl (hp _).ne')).differentiableAt
  have hY' : Differentiable ℝ (fun t => J t ^ β) :=
    fun t => ((hJ t).hasDerivAt.rpow_const (Or.inl (hp _).ne')).differentiableAt
  have hm := tilt_margin_ratio (J := J) (fun t => hp _) hJ h2 hb
    (fun _ ht => tilt_weight_pos hk hu ht) h
  rw [← tilt_translate_divided hY z a b, ← tilt_translate_divided hY z b c]
  apply tilt_weight_secant hY' hk hu hm hc ha
    (sub_le_sub_right hcb z) (sub_le_sub_right hba z) (sub_lt_sub_right hca z)
  rw [show a-z+(b-z)+(c-z) = 0 by linarith,zero_mul]

variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem tilt_spare (hN : 4 ≤ (positiveSupport p).card) (i j k : Fin n) :
    ∃ l, 0 < p l ∧ i ≠ l ∧ j ≠ l ∧ k ≠ l := by
  by_contra! h
  have hs : positiveSupport p ⊆ ({i,j,k} : Finset (Fin n)) := by
    intro l hl
    by_cases he : i = l
    · simp [he]
    by_cases hf : j = l
    · simp [hf]
    have hg := h l (mem_positiveSupport.mp hl) he hf
    simp [hg]
  have ht := Finset.card_le_card hs
  have h1 := Finset.card_insert_le i ({j,k} : Finset (Fin n))
  have h2 := Finset.card_insert_le j ({k} : Finset (Fin n))
  rw [Finset.card_singleton] at h2
  omega

theorem PriceSolution.two_of_weighted_moment (hs : PriceSolution α h p v)
    (ha : triadOrder ≤ α) (hN : 4 ≤ (positiveSupport p).card)
    (hm : (positiveSupport p).card < 737854 →
      ((positiveSupport p).filter (fun l => v l = 0)).card < 47 →
      gaussianM p v 0 < 209/100 →
      (∀ l, 0 < p l → -(9/2) < v l ∧ v l ≤ 0 ∧ gaussianM p v (-v l) < 47/10) →
      ∀ i j k, 0 < p k → p k < p j → p j < p i →
        (∀ l, 0 < p l → v k ≤ v l ∧ v l ≤ v i) →
        (v j - v k) + (v i - v j)/2 + 33*(v i - v j)^2/1600 < 143/40 →
        let z := (v i+v j+v k)/3
        (∀ t, tiltEnv t * gaussianOmega t ≤ deriv (fun y => log (gaussianK p v (z+y))) t) →
        ∀ t ∈ Ioo (-3:ℝ) 3, 0 < tiltMargin (fun y => gaussianJ p v (z+y)) 0.23 0.091 t) :
    (positiveMasses p).card ≤ 2 := by
  apply hs.two_of_finite_sharp_test ha
  intro hN' h0 hM hv i j k hk hkj hji hr hgap
  have hj := hk.trans hkj
  have hi := hj.trans hji
  have hα : 1 < α := by linarith [triad_interval.1]
  have h1 := hs.ordered hα hj hji
  have h2 := hs.ordered hα hk hkj
  have hne : i ≠ j := fun e => hji.ne (congrArg p e.symm)
  have hne' : i ≠ k := fun e => (hkj.trans hji).ne (congrArg p e.symm)
  have hne'' : j ≠ k := fun e => hkj.ne (congrArg p e.symm)
  obtain ⟨l,hl,hil,hjl,hkl⟩ := tilt_spare hN i j k
  have hh := hm hN' h0 hM hv i j k hk hkj hji hr hgap
    (tilt_triple_envelope hi hj hk hl hne hne' hil hne'' hjl hkl
      (h2.trans h1).le h2.le (hr l hl).1)
  apply scorePower_secant_transfer hs.law v h1.le h2.le
    (by norm_num : (1:ℝ) < 1.23) (by linarith [triad_interval.1])
  have he : (1.23:ℝ)-1 = 0.23 := by norm_num
  unfold scorePower
  rw [he]
  exact tilt_margin_secant (gaussianJ_pos hs.law v) (gaussianJ_differentiable hs.law v)
    (gaussianJ_twice hs.law v) (by norm_num) (by norm_num) (by norm_num)
    h2.le h1.le (h2.trans h1) (by linarith [(hv i hi).2.1,(hv k hk).1])
    (by linarith [(hv i hi).2.1,(hv k hk).1]) (by ring) hh

end Selection
