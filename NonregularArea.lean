import ChordStationary
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A weighted triangular-area estimate obtained by comparing the
primitive with the square of the endpoint deficit on each side. -/
noncomputable section
open Real Set
namespace Profiles

theorem deficitArea {f W G : ℝ → ℝ} {u v C P D : ℝ} (huv : u ≤ v)
    (h : ∀ t ∈ Icc u v, HasDerivAt G ((f t-D)*W t) t)
    (hf : ∀ t ∈ Icc u v, ∃ z : ℝ, HasDerivAt f z t ∧
      0 ≤ (f t-D) * (C*z-P*W t)) :
    C*(f u-D)^2 - 2*P*G u ≤ C*(f v-D)^2 - 2*P*G v := by
  let F := fun t => C*(f t-D)^2 - 2*P*G t
  have hd (t : ℝ) (ht : t ∈ Icc u v) : ∃ y, HasDerivAt F y t ∧ 0 ≤ y := by
    obtain ⟨z,hz,hn⟩ := hf t ht
    refine ⟨2*((f t-D)*(C*z-P*W t)), ?_, by linarith⟩
    convert ((((hz.sub_const D).pow 2).const_mul C).sub ((h t ht).const_mul (2*P))) using 1
    norm_num
    ring
  have hm : MonotoneOn F (Icc u v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht
      obtain ⟨_,he,_⟩ := hd t ht
      exact he.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_,he,_⟩ := hd t (interior_subset ht)
      exact he.differentiableAt.differentiableWithinAt
    intro t ht
    obtain ⟨_,he,hn⟩ := hd t (interior_subset ht)
    rw [he.deriv]
    exact hn
  exact hm ⟨le_rfl,huv⟩ ⟨huv,le_rfl⟩ huv

theorem deficitSquare {f W G : ℝ → ℝ} {q b P D K : ℝ}
    (hb : 0 ≤ b) (hq : b ≤ q) (hp : 0 < P) (_hk : 0 < K)
    (hw : Antitone W) (hw' : 0 < W b)
    (he : G 0 = G q) (h : ∀ t ∈ Icc 0 q, HasDerivAt G ((f t-D)*W t) t)
    (h0 : f 0 = 1) (ht : f b = D)
    (hl : ∀ t ∈ Icc 0 b, f t ≤ D ∧ ∃ z ≤ P, HasDerivAt f z t)
    (hr : ∀ t ∈ Icc b q, D ≤ f t ∧ ∃ z, P ≤ K*z ∧ HasDerivAt f z t) :
    (D-1)^2 ≤ K*(f q-D)^2 := by
  have h1 := deficitArea (C := W b) (P := P) hb
    (fun t hu => h t ⟨hu.1,hu.2.trans hq⟩) (by
      intro t hu
      obtain ⟨hle,z,hz,hd⟩ := hl t hu
      refine ⟨z,hd,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr ?_)⟩
      linarith [mul_le_mul_of_nonneg_left hz hw'.le,
        mul_le_mul_of_nonneg_left (hw hu.2) hp.le])
  have h2 := deficitArea (C := W b*K) (P := P) hq
    (fun t hu => h t ⟨hb.trans hu.1,hu.2⟩) (by
      intro t hu
      obtain ⟨hle,z,hz,hd⟩ := hr t hu
      refine ⟨z,hd,mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr ?_)⟩
      linarith [mul_le_mul_of_nonneg_left hz hw'.le,
        mul_le_mul_of_nonneg_left (hw hu.1) hp.le])
  rw [ht, h0, he] at h1
  rw [ht] at h2
  apply le_of_mul_le_mul_left _ hw'
  linarith

theorem deficit257 {f a : ℝ → ℝ} {q b P β S Λ : ℝ}
    (hb : 0 ≤ b) (hq : b ≤ q) (hp : 0 < P) (hβ : 0 < β) (hs : 0 < S)
    (he : β*(a q-a 0) = Λ*(1-exp (-(β*q))))
    (ha : ∀ t ∈ Icc 0 q, HasDerivAt a (f t * exp (-(β*t)) / S) t)
    (h0 : f 0 = 1) (ht : f b = Λ*S)
    (hl : ∀ t ∈ Icc 0 b, f t ≤ Λ*S ∧ ∃ z ≤ P, HasDerivAt f z t)
    (hr : ∀ t ∈ Icc b q, Λ*S ≤ f t ∧ ∃ z, P ≤ (1+11*q)*z ∧ HasDerivAt f z t) :
    (Λ*S-1)/√(1+11*q) ≤ f q-Λ*S := by
  have hw : Antitone (fun t => β*exp (-(β*t))) :=
    fun _ _ h => mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h hβ.le))) hβ.le
  have hk : 0 < 1+11*q := by linarith
  have hi : chordMeanPrimitive a β S Λ 0 = chordMeanPrimitive a β S Λ q := by
    simp only [chordMeanPrimitive, mul_zero, neg_zero, exp_zero]
    have hh := congrArg (fun x => S*x) he
    dsimp only at hh
    linarith
  have hd := deficitSquare (K := 1+11*q) hb hq hp hk hw (by positivity) hi
    (fun t hu => by
      convert chordMean_derivative (f := f) (Λ := Λ) hs (ha t hu) using 1
      ring) h0 ht hl hr
  rw [div_le_iff₀ (sqrt_pos.mpr hk)]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (mul_nonneg (sub_nonneg.mpr (hr q ⟨hq,le_rfl⟩).1)
    (sqrt_nonneg _))
  rw [mul_pow,sq_sqrt hk.le, mul_comm _ (1+11*q)]
  exact hd

end Profiles
