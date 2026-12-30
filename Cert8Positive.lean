import Cert8Rows
import ZoneExtract
import Cert8Bound
import Cert8Form

/-! A uniform positive minorant on the real interval for the 31
explicit rational fits. The sampling error is a separate question. -/
noncomputable section
open Polynomial Real Set
namespace Selection

theorem cert8_patch {xs : List ℤ} (hn : xs.length = 88) (hw : ∀ x ∈ xs, |x| ≤ 10^32)
    {a b : ℤ} (ha : |a| ≤ 2) (hb : |b| ≤ 2)
    (hp : cert8Direct a b xs = true) {t : ℝ} (hl : a ≤ 2*cos t) (hu : 2*cos t < b) :
    0 ≤ zoneCosFit 384 (cert8At xs) t := by
  let z : ℝ := (2*cos t-a)/(b-2*cos t)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le)
  have hr : 0 < 2*(1+z) := by positivity
  have hk : (cert8Lin 2 2).eval₂ (Int.castRingHom ℝ) z = 2*(1+z) := by
    simp [cert8Lin];ring
  have ht : (cert8Lin a b).eval₂ (Int.castRingHom ℝ) z = 2*(1+z)*cos t := by
    simp only [cert8Lin,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,Int.coe_castRingHom]
    have he : z*(b-2*cos t) = 2*cos t-a := div_mul_cancel₀ _ (sub_pos.mpr hu).ne'
    linarith only [he]
  have h := (cert8_expand _ _ _ z t hk ht xs).1
  have hu' := mul_nonneg hr.le (cert8_eval_pos ha hb hn hw hp hz)
  rw [h] at hu'
  rw [cert8_fit xs t (by omega)]
  exact nonneg_of_mul_nonneg_right hu' (pow_pos hr _)

theorem cert8_inner (i : Fin 31) (t : ℝ) (ht : cos t < 1) :
    0 ≤ zoneCosFit 384 (cert8At (cert8Coeffs i.val)) t := by
  obtain ⟨hn,hw,h1,h2,h3⟩ := cert8_test i
  rcases lt_or_ge (cos t) 0 with h|h
  · apply cert8_patch hn hw (by norm_num) (by norm_num) h1
    · push_cast; linarith only [neg_one_le_cos t]
    · push_cast; linarith only [h]
  rcases lt_or_ge (2*cos t) 1 with h'|h'
  · apply cert8_patch hn hw (by norm_num) (by norm_num) h2
    · push_cast; linarith only [h]
    · push_cast; exact h'
  apply cert8_patch hn hw (by norm_num) (by norm_num) h3
  · push_cast; exact h'
  · push_cast; linarith only [ht]

theorem cert8_minorant (i : Fin 31) (t : ℝ) :
    0 ≤ zoneCosFit 384 (cert8At (cert8Coeffs i.val)) t := by
  · let a := cert8At (cert8Coeffs i.val)
    have hc : Continuous (fun x => zoneCosFit 384 a (arccos x)) := by
      unfold zoneCosFit
      exact continuous_finset_sum _ fun _ _ => continuous_const.mul
        (continuous_cos.comp (continuous_const.mul continuous_arccos))
    have hclosed : IsClosed {x | 0 ≤ zoneCosFit 384 a (arccos x)} :=
      isClosed_le continuous_const hc
    have hsub : Ico (-1:ℝ) 1 ⊆ {x | 0 ≤ zoneCosFit 384 a (arccos x)} := by
      intro x hx
      exact cert8_inner i _ ((cos_arccos hx.1 hx.2.le).trans_lt hx.2)
    have hh := closure_minimal hsub hclosed
    rw [closure_Ico (by norm_num : (-1:ℝ)≠1)] at hh
    have he : zoneCosFit 384 a t = zoneCosFit 384 a (arccos (cos t)) :=
      Finset.sum_congr rfl fun j _ => congrArg (a j * ·)
        (zone_cos_eq (cos_arccos (neg_one_le_cos t) (cos_le_one t)).symm j)
    change 0 ≤ zoneCosFit 384 a t
    rw [he]
    exact hh ⟨neg_one_le_cos t,cos_le_one t⟩

end Selection
