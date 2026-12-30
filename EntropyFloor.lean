import RenyiLaw
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Tactic.Ring

/-!
# Saturation at a lower bound on Rényi entropy

A law with strict slack and nonnegative entropy threshold has two positive
coordinates. Small transfers of mass in both directions stay on its face
and remain feasible. Strict concavity then rules out a minimum at that law.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {i j : Fin n} {α h t : ℝ}
  {F : (Fin n → ℝ) → ℝ}

/-- Move signed mass from j to i. -/
def massTransfer (p : Fin n → ℝ) (i j : Fin n) (t : ℝ) (k : Fin n) : ℝ :=
  p k + (if k = i then t else 0) - (if k = j then t else 0)

theorem massTransfer_zero (p : Fin n → ℝ) (i j : Fin n) : massTransfer p i j 0 = p := by
  funext k
  simp [massTransfer]

theorem massTransfer_continuous (p : Fin n → ℝ) (i j : Fin n) :
    Continuous (massTransfer p i j) := by
  apply continuous_pi
  intro k
  unfold massTransfer
  split_ifs <;> fun_prop

theorem massTransfer_law (hp : Law p) (hij : i ≠ j) (ht : t ∈ Set.Ioo (-p i) (p j)) :
    Law (massTransfer p i j t) := by
  constructor
  · intro k
    by_cases hi : k = i
    · subst k
      simp [massTransfer, hij]
      linarith [ht.1]
    by_cases hj : k = j
    · subst k
      simp only [massTransfer, if_neg hi, if_pos rfl, add_zero]
      exact sub_nonneg.mpr ht.2.le
    simpa [massTransfer, hi, hj] using hp.1 k
  · simp [massTransfer, sum_sub_distrib, sum_add_distrib, hp.2]

theorem massTransfer_midpoint (p : Fin n → ℝ) (i j : Fin n) (t : ℝ) :
    (1/2 : ℝ) • massTransfer p i j t + (1/2 : ℝ) • massTransfer p i j (-t) = p := by
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, massTransfer]
  split_ifs <;> ring

theorem massTransfer_distinct (p : Fin n → ℝ) (hij : i ≠ j) (ht : 0 < t) :
    massTransfer p i j t ≠ massTransfer p i j (-t) := by
  intro he
  have hi := congrFun he i
  simp [massTransfer, hij] at hi
  linarith

/-- The perturbations can be taken inside any prescribed neighborhood. -/
theorem entropy_slack_midpoint (hα : 1 < α) (hh : 0 ≤ h) (hp : Law p)
    (he : h < entropy α p) {U : Set (Fin n → ℝ)} (hU : U ∈ 𝓝 p) :
    ∃ q r : Fin n → ℝ, q ∈ U ∧ r ∈ U ∧ Law q ∧ Law r ∧ h < entropy α q ∧
      h < entropy α r ∧ q ≠ r ∧ (1/2 : ℝ) • q + (1/2 : ℝ) • r = p := by
  have hcard : 1 < (positiveSupport p).card :=
    lt_of_le_of_ne (support_pos hp)
      (fun e => (hh.trans_lt he).ne' ((entropy_eq_zero_iff hp hα).mpr e.symm))
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hcard
  have hI : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Set.Ioo (-p i) (p j) :=
    Ioo_mem_nhds (neg_lt_zero.mpr (mem_positiveSupport.mp hi)) (mem_positiveSupport.mp hj)
  have hl := hI.mono fun _ ht => massTransfer_law hp hij ht
  have ht : Tendsto (massTransfer p i j) (𝓝 0) (𝓝 p) := by
    simpa only [massTransfer_zero] using
      ((massTransfer_continuous p i j).continuousAt (x := 0)).tendsto
  have ht' : Tendsto (massTransfer p i j) (𝓝 0) (𝓝[{q | Law q}] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,hl⟩
  have hH := ((entropy_continuousOn n hα p hp).tendsto.comp ht').eventually (lt_mem_nhds he)
  have hu : ∀ᶠ t : ℝ in 𝓝 0, massTransfer p i j t ∈ U := ht hU
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp (hu.and (hl.and hH))
  have hdist : dist (δ/2) 0 < δ := by
    rw [Real.dist_0_eq_abs, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hp' := hδ' hdist
  have hm' := hδ' (show dist (-(δ/2)) 0 < δ by
    rwa [Real.dist_0_eq_abs, abs_neg, ← Real.dist_0_eq_abs])
  exact ⟨_, _, hp'.1, hm'.1, hp'.2.1, hm'.2.1, hp'.2.2, hm'.2.2,
    massTransfer_distinct p hij (half_pos hδ), massTransfer_midpoint p i j _⟩

theorem entropy_floor_local (hα : 1 < α) (hh : 0 ≤ h)
    (hF : StrictConcaveOn ℝ {p | Law p} F) (hp : Law p) (he : h ≤ entropy α p)
    (hm : IsLocalMinOn F {q | Law q ∧ h ≤ entropy α q} p) : entropy α p = h := by
  by_contra hne
  have hu : {q | q ∈ {x | Law x ∧ h ≤ entropy α x} → F p ≤ F q} ∈ 𝓝 p :=
    eventually_nhdsWithin_iff.mp hm
  obtain ⟨q,r,hq,hr,hq',hr',heq,her,hqr,he'⟩ :=
    entropy_slack_midpoint hα hh hp (lt_of_le_of_ne he (Ne.symm hne)) hu
  have h1 : F p ≤ F q := hq ⟨hq',heq.le⟩
  have h2 : F p ≤ F r := hr ⟨hr',her.le⟩
  have hc := hF.2 hq' hr' hqr (half_pos zero_lt_one) (half_pos zero_lt_one)
    (by norm_num)
  rw [he', smul_eq_mul, smul_eq_mul] at hc
  linarith

theorem entropy_floor_minimum (hα : 1 < α) (hh : 0 ≤ h)
    (hF : StrictConcaveOn ℝ {p | Law p} F) (hp : Law p) (he : h ≤ entropy α p)
    (hm : IsMinOn F {q | Law q ∧ h ≤ entropy α q} p) : entropy α p = h :=
  entropy_floor_local hα hh hF hp he hm.localize

theorem entropy_floor_compact (n : ℕ) (hα : 1 < α) (h : ℝ) :
    IsCompact {q : Fin n → ℝ | Law q ∧ h ≤ entropy α q} := by
  have hc : IsCompact {q : Fin n → ℝ | Law q} := isCompact_stdSimplex (Fin n)
  exact hc.of_isClosed_subset
    (hc.isClosed.isClosed_le (continuousOn_const (c := h)) (entropy_continuousOn n hα))
    (fun _ hq => hq.1)

/-- With compact attainment, minimizing over the entropy level or over the
corresponding superlevel picks exactly the same laws. -/
theorem entropy_floor_minimizers_iff (hα : 1 < α) (hh : 0 ≤ h)
    (hF : StrictConcaveOn ℝ {p | Law p} F)
    (hc : ContinuousOn F {q | Law q ∧ h ≤ entropy α q}) (hp : Law p) :
    (h ≤ entropy α p ∧ IsMinOn F {q | Law q ∧ h ≤ entropy α q} p) ↔
    (entropy α p = h ∧ IsMinOn F {q | Law q ∧ entropy α q = h} p) := by
  constructor
  · rintro ⟨he,hm⟩
    refine ⟨entropy_floor_minimum hα hh hF hp he hm, ?_⟩
    exact isMinOn_iff.mpr fun q hq => isMinOn_iff.mp hm q ⟨hq.1,hq.2.ge⟩
  · rintro ⟨he,hm⟩
    obtain ⟨q,⟨hq,heq⟩,hmq⟩ := (entropy_floor_compact n hα h).exists_isMinOn
      ⟨p,hp,he.ge⟩ hc
    have eq := entropy_floor_minimum hα hh hF hq heq hmq
    have hle := isMinOn_iff.mp hm q ⟨hq,eq⟩
    exact ⟨he.ge, isMinOn_iff.mpr fun r hr => hle.trans (isMinOn_iff.mp hmq r hr)⟩

end Selection

