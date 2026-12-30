import NonregularArea

noncomputable section
open Real Set
namespace Profiles

theorem deficit_general {f a : ℝ → ℝ} {q b P β S Λ K : ℝ} (hk : 0 < K)
    (hb : 0 ≤ b) (hq : b ≤ q) (hp : 0 < P) (hβ : 0 < β) (hs : 0 < S)
    (he : β*(a q-a 0) = Λ*(1-exp (-(β*q))))
    (ha : ∀ t ∈ Icc 0 q, HasDerivAt a (f t * exp (-(β*t)) / S) t)
    (h0 : f 0 = 1) (ht : f b = Λ*S)
    (hl : ∀ t ∈ Icc 0 b, f t ≤ Λ*S ∧ ∃ z ≤ P, HasDerivAt f z t)
    (hr : ∀ t ∈ Icc b q, Λ*S ≤ f t ∧ ∃ z, P ≤ (K)*z ∧ HasDerivAt f z t) :
    (Λ*S-1)/√(K) ≤ f q-Λ*S := by
  have hw : Antitone (fun t => β*exp (-(β*t))) :=
    fun _ _ h => mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h hβ.le))) hβ.le
  have hi : chordMeanPrimitive a β S Λ 0 = chordMeanPrimitive a β S Λ q := by
    simp only [chordMeanPrimitive, mul_zero, neg_zero, exp_zero]
    have hh := congrArg (fun x => S*x) he
    dsimp only at hh
    linarith
  have hd := deficitSquare (K := K) hb hq hp hk hw (by positivity) hi
    (fun t hu => by
      convert chordMean_derivative (f := f) (Λ := Λ) hs (ha t hu) using 1
      ring) h0 ht hl hr
  rw [div_le_iff₀ (sqrt_pos.mpr hk)]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (mul_nonneg (sub_nonneg.mpr (hr q ⟨hq,le_rfl⟩).1)
    (sqrt_nonneg _))
  rw [mul_pow,sq_sqrt hk.le, mul_comm _ (K)]
  exact hd

end Profiles
