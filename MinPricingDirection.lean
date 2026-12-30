import GaussianExtrema
import PowerGain

/-! Tangent tests at a global minimum. Small supported perturbations
with a strictly negative first variation of the power sum have strictly
larger entropy. This also covers faces with zero coordinates. -/

noncomputable section
open Filter Set Real
open scoped Topology
namespace Selection
variable {n : ℕ} {p d : Fin n → ℝ} {α : ℝ}

def faceDirection (p d : Fin n → ℝ) : Prop :=
  (∀ i, p i = 0 → d i = 0) ∧ ∑ i, d i = 0

def lawLine (p d : Fin n → ℝ) (t : ℝ) (i : Fin n) := p i + t * d i

def pricePair (d c : Fin n → ℝ) := ∑ i, d i * c i

def massWeight (p : Fin n → ℝ) (α : ℝ) (i : Fin n) := (p i)^(α-1)

theorem lawLine_zero (p d : Fin n → ℝ) : lawLine p d 0 = p := by
  ext i
  simp [lawLine]

theorem lawLine_face (hp : Law p) (hd : faceDirection p d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Law (lawLine p d t) ∧
      ∀ i, 0 < lawLine p d t i → 0 < p i := by
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ lawLine p d t i := by
    apply eventually_all.mpr
    intro i
    rcases (hp.1 i).eq_or_lt with hi | hi
    · exact Eventually.of_forall fun t => by simp [lawLine, hd.1 i hi.symm, ← hi]
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    have hl : Tendsto (fun t : ℝ => p i + t * d i) (𝓝[>] (0 : ℝ)) (𝓝 (p i)) := by
      simpa using (ht.mul_const (d i)).const_add (p i)
    exact (hl.eventually (lt_mem_nhds hi)).mono fun _ ht' => le_of_lt ht'
  filter_upwards [he] with t ht
  refine ⟨⟨ht, ?_⟩, ?_⟩
  · simp only [lawLine, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hd.2, mul_zero, add_zero]
  · intro i hi
    exact lt_of_le_of_ne (hp.1 i) fun heq => by
      simp [lawLine, hd.1 i heq.symm, ← heq] at hi


theorem lawLine_derivative (ha : 1 < α) (p d : Fin n → ℝ) :
    HasDerivAt (fun t => ∑ i, lawLine p d t i ^ α)
      (α * pricePair d (massWeight p α)) 0 := by
  have hi (i : Fin n) : HasDerivAt (fun t => lawLine p d t i ^ α)
      (α * (d i * massWeight p α i)) 0 := by
    have hl : HasDerivAt (fun t => lawLine p d t i) (d i) 0 := by
      simpa only [lawLine, one_mul] using
        (((hasDerivAt_id' (0 : ℝ)).mul_const (d i)).const_add (p i))
    convert hl.rpow_const (p := α) (Or.inr ha.le) using 1
    rw [lawLine_zero, massWeight]
    ring
  unfold pricePair
  rw [Finset.mul_sum]
  exact HasDerivAt.sum (A := fun i t => lawLine p d t i ^ α) (fun i _ => hi i)

theorem lawLine_gain (ha : 1 < α) (hp : Law p) (hd : faceDirection p d)
    (hneg : pricePair d (massWeight p α) < 0) :
    ∃ t : ℝ, 0 < t ∧ Law (lawLine p d t) ∧
      (∀ i, 0 < lawLine p d t i → 0 < p i) ∧ entropy α p < entropy α (lawLine p d t) := by
  have hn := mul_neg_of_pos_of_neg (show 0 < α by linarith) hneg
  have ht := (lawLine_derivative ha p d).tendsto_slope_zero_right
  have htpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht', ⟨hq, hs⟩, hlt⟩ := (htpos.and
    ((lawLine_face hp hd).and (ht.eventually (gt_mem_nhds hn)))).exists
  change 0 < t at ht'
  change t⁻¹ • ((∑ i, lawLine p d (0+t) i ^ α) - (∑ i, lawLine p d 0 i ^ α)) < 0 at hlt
  rw [zero_add, lawLine_zero, smul_eq_mul, inv_mul_eq_div, div_lt_iff₀ ht', zero_mul,
    sub_neg] at hlt
  refine ⟨t, ht', hq, hs, ?_⟩
  unfold entropy
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_neg_right (log_lt_log (power_sum_pos hq α) hlt)
    (inv_lt_zero.mpr (sub_neg.mpr ha))


theorem pricePair_line (p d c : Fin n → ℝ) (t : ℝ) :
    pricePair (lawLine p d t) c = pricePair p c + t * pricePair d c := by
  simp only [pricePair, lawLine, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]

variable [NeZero n] {c : Fin n → ℝ} {r : Fin n → Fin n}

def gaussianFaceCost (r : Fin n → Fin n) (p c : Fin n → ℝ) :=
  cost (gaussianSpace n) (fun i x => x i) r p c

theorem minPrice_direction (ha : 1 < α) (hp : Law p) (hr : Active p r)
    (hmin : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = entropy α p} p)
    (hc : ∀ u, gaussianFaceCost r p c ≤ gaussianFaceCost r p u)
    (hd : faceDirection p d) (hneg : pricePair d (massWeight p α) < 0) :
    pricePair d c < 0 := by
  obtain ⟨t, ht, hq, hs, hlt⟩ := lawLine_gain ha hp hd hneg
  have hi := (canonical_scores n).1
  have hw : gaussianFaceCost r p c ≤ gaussianWidth p := by
    rw [gaussianWidth, width_eq_faceInf hi hp hr]
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨u, rfl⟩
    exact hc u
  have hq' : gaussianWidth (lawLine p d t) ≤ gaussianFaceCost r (lawLine p d t) c :=
    width_le_containing_face hi hq hr hs c
  have he := (hw.trans_lt (gaussian_min_strict ha hp hq hlt hmin)).trans_le hq'
  have hde : pricePair (lawLine p d t) c < pricePair p c := (sub_lt_sub_iff_left _).mp he
  rw [pricePair_line] at hde
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith

end Selection
