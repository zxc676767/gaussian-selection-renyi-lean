import Run18MixLaw
import Run18BinaryProfile

/-! Shannon chain rule for a disjoint mixture, allowing zero coordinates. -/
noncomputable section
open Set Real
namespace Selection

variable {n : ℕ} {p q : Fin n → ℝ} {b : ℝ}

def mix18H (p : Fin n → ℝ) : ℝ := -(∑ i, p i * log (p i))

theorem mix18_log (hp : Law p) (hb : 0 < b) {r : Fin n → ℝ}
    (he : ∀ i, 0 < p i → r i = b*p i) :
    ∑ i, p i * log (r i) = log b - mix18H p := by
  calc
    _ = ∑ i, (p i*log b + p i*log (p i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases (hp.1 i).eq_or_lt with h|h
      · simp only [←h,zero_mul,add_zero]
      rw [he _ h,Real.log_mul hb.ne' h.ne',mul_add]
    _ = _ := by
      simp only [Finset.sum_add_distrib,←Finset.sum_mul,hp.2,one_mul,mix18H,sub_neg_eq_add]

theorem mix18_chain (hp : Law p) (hq : Law q)
    (hd : Disjoint (positiveSupport p) (positiveSupport q)) (hb : b ∈ Ioo (0:ℝ) 1) :
    mix18H (mix18P b p q) = b * mix18H p + (1-b) * mix18H q + bin18H b := by
  have ha (i) (h : 0 < p i) : mix18P b p q i = b * p i := by
    rw [mix18P,mix18_other hq hd h,mul_zero,add_zero]
  have hc (i) (h : 0 < q i) : mix18P b p q i = (1-b) * q i := by
    rw [mix18P,mix18_other hp hd.symm h,mul_zero,zero_add]
  rw [mix18H,mix18_split p q (fun i => log (mix18P b p q i)),
    mix18_log hp hb.1 ha,mix18_log hq (sub_pos.mpr hb.2) hc,bin18H]
  ring

end Selection
