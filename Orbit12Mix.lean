import Stable11Size
import Orbit11Dimension

/-! Strict Rényi quasiconcavity on all faces, including zero entries,
and exact width endpoints. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection
variable {n : ℕ} {α h : ℝ} {p q : Fin n → ℝ}

theorem orbit12_power (ha : 1 < α) (hp : Law p) (hq : Law q) :
    entropy α p ≤ entropy α q ↔ ∑ i, q i ^ α ≤ ∑ i, p i ^ α := by
  rw [entropy,entropy,div_le_iff_of_neg (sub_neg.mpr ha),
    div_mul_cancel₀ _ (sub_neg.mpr ha).ne,
    log_le_log_iff (power_sum_pos hq α) (power_sum_pos hp α)]

theorem orbit12_strict_power (n : ℕ) (ha : 1 < α) :
    StrictConvexOn ℝ {p : Fin n → ℝ | Law p} (fun p => ∑ i, p i ^ α) := by
  refine ⟨convex_stdSimplex ℝ (Fin n),?_⟩
  intro p hp q hq hne a b h1 h2 hs
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
  · exact (strictConvexOn_rpow ha).convexOn.2 (hp.1 j) (hq.1 j) h1.le h2.le hs
  exact (strictConvexOn_rpow ha).2 (hp.1 i) (hq.1 i) hi h1 h2 hs

theorem orbit12_improve_up [NeZero n] (ha : 1 < α) (hp : Law p) (hq : Law q)
    (hW : gaussianWidth p < gaussianWidth q) :
    ∃ r : Fin n → ℝ, Law r ∧ gaussianWidth r = gaussianWidth q ∧ entropy α p < entropy α r := by
  let u := nearUniform n
  have hu : Law u := nearUniform_law (NeZero.pos n)
  have he : entropy α u = log n :=
    (entropy_eq_log_iff hu ha).mpr (fun i => by simp [u,nearUniform,one_div])
  have hp' : entropy α p < entropy α u := by
    refine lt_of_le_of_ne ((entropy_le_log hp ha).trans_eq he.symm) ?_
    intro e
    have hpu : p = u := by
      ext i
      rw [(entropy_eq_log_iff hp ha).mp (e.trans he) i,
        (entropy_eq_log_iff hu ha).mp he i]
    exact hW.not_le ((stable11_cap hq).trans_eq (congrArg gaussianWidth hpu.symm))
  have hs : segment ℝ p u ⊆ {r | Law r} := (convex_stdSimplex ℝ (Fin n)).segment_subset hp hu
  have hc := (convex_segment (𝕜 := ℝ) p u).isPreconnected
  obtain ⟨r,hr,hw⟩ := hc.intermediate_value (left_mem_segment ℝ p u) (right_mem_segment ℝ p u)
    ((gaussianWidth_continuous n).mono hs)
    (show gaussianWidth q ∈ Icc (gaussianWidth p) (gaussianWidth u) from ⟨hW.le,stable11_cap hq⟩)
  have hr' := hs hr
  refine ⟨r,hr',hw,?_⟩
  obtain ⟨a,b,ha0,hb0,hab,rfl⟩ := hr
  have hb : 0 < b := by
    refine hb0.lt_of_ne ?_
    intro e
    rw [←e,show a=1 by linarith only [hab,e],zero_smul,one_smul,add_zero] at hw
    exact hW.ne hw
  have hpow : ∑ i, u i ^ α < ∑ i, p i ^ α :=
    lt_of_not_ge (fun h => hp'.not_le ((orbit12_power ha hu hp).mpr h))
  apply lt_of_not_ge
  rw [ge_iff_le,orbit12_power ha hr' hp]
  have hconv := (orbit12_strict_power n ha).convexOn.2 hp hu ha0 hb0 hab
  exact not_le_of_gt (hconv.trans_lt (calc
    a * (∑ i, p i ^ α) + b * (∑ i, u i ^ α) < a * (∑ i, p i ^ α) + b * (∑ i, p i ^ α) :=
      add_lt_add_left (mul_lt_mul_of_pos_left hpow hb) _
    _ = ∑ i, p i ^ α := by rw [← add_mul,hab,one_mul]))

variable [NeZero n]

theorem orbit12_nonneg (hp : Law p) : 0 ≤ gaussianWidth p :=
  width_nonneg (canonical_scores n).1 (canonical_scores n).2.1 hp

theorem orbit12_vertex (hp : Law p) (h1 : (positiveSupport p).card = 1) :
    gaussianWidth p = 0 := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h1
  obtain ⟨r,hr⟩ := active_exists hp
  have h := width_le_faceCost (canonical_scores n).1 hp hr 0
  rw [cost,faceB_supportMax hp hr] at h
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,sub_zero] at h
  apply le_antisymm _ (orbit12_nonneg hp)
  refine h.trans ?_
  rw [← (canonical_scores n).2.1 i]
  apply integral_mono (supportMax_integrable hp 0) ((canonical_scores n).1 i)
  intro x
  apply Finset.sup'_le
  intro j hj
  have hj' : j = i := Finset.mem_singleton.mp (hi ▸ hj)
  simp [hj']

end Selection
