import Sharp10Calibration

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {F D E G : ℝ → ℝ} {h k : ℝ}

theorem triad11_rolle {a b : ℝ} (hab : a < b) (hd : ∀ t, HasDerivAt F (D t) t)
    (ha : F a = 0) (hb : F b = 0) : ∃ t ∈ Ioo a b, D t = 0 := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F D hab
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  refine ⟨t,ht,?_⟩
  rw [he,hb,ha,sub_zero,zero_div]

theorem triad11_hermite (hh : 0 < h) (hk : h < k)
    (hd : ∀ t, HasDerivAt F (D t) t)
    (he : ∀ t, HasDerivAt D (E t) t)
    (hg : ∀ t, HasDerivAt E (G t) t) :
    ∃ a b : ℝ, F h = F 0 + D 0*h + a*h^2 + b*h^3 ∧
      F k = F 0 + D 0*k + a*k^2 + b*k^3 ∧
      (∃ t ∈ Ioo (0:ℝ) h, E t = 2*a+6*b*t) ∧
      (∃ t ∈ Ioo (0:ℝ) k, G t = 6*b) := by
  let A := (F h-F 0-D 0*h)/h^2
  let B := (F k-F 0-D 0*k)/k^2
  let b := (B-A)/(k-h)
  let a := A-b*h
  have heq : b*(k-h) = B-A := div_mul_cancel₀ _ (sub_pos.mpr hk).ne'
  have h1 : F h = F 0 + D 0*h + a*h^2 + b*h^3 := by
    have e : A*h^2 = F h-F 0-D 0*h := div_mul_cancel₀ _ (pow_pos hh _).ne'
    unfold a
    linarith only [e]
  have h2 : F k = F 0 + D 0*k + a*k^2 + b*k^3 := by
    have e : B*k^2 = F k-F 0-D 0*k := div_mul_cancel₀ _ (pow_pos (hh.trans hk) _).ne'
    unfold a
    linarith only [e,congrArg (fun x => x*k^2) heq]
  let f := fun t => F t-(F 0 + D 0*t + a*t^2 + b*t^3)
  let d := fun t => D t-(D 0 + 2*a*t + 3*b*t^2)
  let e := fun t => E t-(2*a+6*b*t)
  let g := fun t => G t-6*b
  have hfd (t) : HasDerivAt f (d t) t := by
    have ht := hasDerivAt_id' t
    convert (hd t).sub (((((ht.const_mul (D 0)).const_add (F 0)).add
      ((ht.pow 2).const_mul a)).add ((ht.pow 3).const_mul b))) using 1
    unfold d
    push_cast
    ring
  have hde (t) : HasDerivAt d (e t) t := by
    have ht := hasDerivAt_id' t
    convert (he t).sub ((((ht.const_mul (2*a)).const_add (D 0)).add
      ((ht.pow 2).const_mul (3*b)))) using 1
    unfold e
    push_cast
    ring
  have heg (t) : HasDerivAt e (g t) t := by
    convert (hg t).sub (((hasDerivAt_id' t).const_mul (6*b)).const_add (2*a)) using 1
    unfold g
    ring
  have hf0 : f 0 = 0 := by simp [f]
  have hd0 : d 0 = 0 := by simp [d]
  obtain ⟨u,hu,eu⟩ := triad11_rolle hh hfd hf0 (sub_eq_zero.mpr h1)
  obtain ⟨v,hv,ev⟩ := triad11_rolle hk hfd (sub_eq_zero.mpr h1) (sub_eq_zero.mpr h2)
  obtain ⟨s,hs,es⟩ := triad11_rolle hu.1 hde hd0 eu
  obtain ⟨t,ht,et⟩ := triad11_rolle (hu.2.trans hv.1) hde eu ev
  obtain ⟨z,hz,ez⟩ := triad11_rolle (hs.2.trans ht.1) heg es et
  exact ⟨a,b,h1,h2,⟨s,⟨hs.1,hs.2.trans hu.2⟩,sub_eq_zero.mp es⟩,
    ⟨z,⟨hs.1.trans hz.1,hz.2.trans (ht.2.trans hv.2)⟩,sub_eq_zero.mp ez⟩⟩

end Selection
