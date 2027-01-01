import Run18BulkRate
import Run18BulkSecant

/-! A dimension-free cost for a leading label. Only the top
offset is used in the Gaussian reverse estimate. -/
noncomputable section
open Real SharpGap Set Filter
open scoped Topology
namespace Selection


def bulk18Budget (D : ℝ) := 2+(1/D)^2/2+log (1/D+1)+4*(1/D)^2

theorem bulk18_positive {D : ℝ} (hd : 0 < D) : 0 < bulk18Budget D := by
  have ht := log_nonneg (show 1 ≤ 1/D+1 from le_add_of_nonneg_left (by positivity))
  unfold bulk18Budget
  positivity

variable {n : ℕ} [NeZero n] {p v : Fin n → ℝ} {a h D : ℝ} {i j k : Fin n}

theorem PriceSolution.bulk18_mass (hs : PriceSolution a h p v) (ha : 1 < a)
    (hp : ∀ l, 0 < p l) (hk : ∀ l, p k ≤ p l)
    (hkj : p k < p j) (hji : p j ≤ p i) (hi : v i = 0) (hne : i ≠ j)
    (hm : IsLocalMaxOn gaussianWidth
       {q | Law q ∧ entropy a q = h ∧ positiveSupport q = positiveSupport p} p)
    (hd : 0 < D) (hD : D ≤ bulk18Space n (a-1)) :
    exp (-bulk18Budget D) < p j := by
  have hx := hs.rank_max_split ha (hp k) hkj hji hne hm
  have hr := hs.bulk18_rate ha hp hk hkj hji hx hd hD
  have hv := hs.rank_le ha (hp j) hji
  have hl := (bulk18_low hs.law v hv).trans_lt hr
  rw [hi,neg_zero] at hl
  obtain ⟨_,_,_,hw⟩ := hs.price
  have ht := gap8_mass_from_score hs.law (fun l hl => (hw l hl).1) hl
  have ht' := hs.mass i (hp i)
  rw [hi] at ht'
  rw [← ht'] at ht
  rw [← lt_log_iff_exp_lt (hp j),bulk18Budget]
  linarith only [hs.bulk18_cost (hp i) (hp j) hv hr.le,ht,
    gap8_threshold_bound (one_div_pos.mpr hd)]

end Selection
