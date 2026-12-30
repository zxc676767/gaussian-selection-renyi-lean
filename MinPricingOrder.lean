import WinningStrip
import GaussianExtrema

/-! Strict ordering of winning masses from strict ordering of prices
on any positive face. The transposed event is a proper subset, as
witnessed by a near-tie box of positive Gaussian probability. -/
noncomputable section
open MeasureTheory Set
namespace Selection

variable {n : ℕ} {i j : Fin n} {p c : Fin n → ℝ} {r : Fin n → Fin n}

def winRegion (p c : Fin n → ℝ) (i : Fin n) : Set (Fin n → ℝ) :=
  {x | Wins p (fun k => x k + c k) i}

def swapRegion (p c : Fin n → ℝ) (i j : Fin n) : Set (Fin n → ℝ) :=
  {x | Wins p (fun k => x (Equiv.swap i j k) + c k) j}

theorem swapRegion_subset (hi : 0 < p i) (hc : c j < c i) :
    swapRegion p c i j ⊆ winRegion p c i := by
  have hij : i ≠ j := fun he => hc.ne (congrArg c he.symm)
  intro x hx
  refine ⟨hi, ?_⟩
  intro k hk hki
  change x k + c k < x i + c i
  by_cases hkj : k = j
  · subst k
    have h := hx.2 i hi hij
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at h
    linarith
  have h := hx.2 k hk hkj
  simp only [Equiv.swap_apply_of_ne_of_ne hki hkj, Equiv.swap_apply_right] at h
  linarith

theorem stripBox_winRegion (hi : 0 < p i) (t : ℝ) :
    stripBox c i j 0 t ⊆ winRegion p c i := by
  intro x hx
  refine ⟨hi, ?_⟩
  intro k _ hki
  have h := (strip_bounds hx k).2
  have h' := (strip_i hx).1
  have h'' := (strip_i hx).2
  simp only [stripHi, if_neg hki] at h
  change x k + c k < x i + c i
  split at h <;> linarith

theorem stripBox_swap_disjoint (hi : 0 < p i) (hc : c j < c i)
    {t : ℝ} (ht : t ≤ c i - c j) :
    Disjoint (swapRegion p c i j) (stripBox c i j 0 t) := by
  have hij : i ≠ j := fun he => hc.ne (congrArg c he.symm)
  apply Set.disjoint_left.mpr
  intro x hx hbox
  have h := hx.2 i hi hij
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at h
  have h' := (strip_bounds hbox j).1
  simp only [stripLo, if_neg hij.symm, if_pos rfl, if_true] at h'
  linarith [(strip_i hbox).2]


theorem swapRegion_measure (p c : Fin n → ℝ) (i j : Fin n) :
    gaussianSpace n (swapRegion p c i j) = gaussianSpace n (winRegion p c j) := by
  let σ := Equiv.swap i j
  have hm : MeasurableSet (winRegion p c j) :=
    wins_measurable (Z := fun (i : Fin n) (x : Fin n → ℝ) => x i)
      (fun i => measurable_pi_apply i) p c j
  have he := canonical_exchangeable n σ
  have ha := congrArg (fun μ : Measure (Fin n → ℝ) => μ (winRegion p c j)) he
  dsimp only at ha
  rw [Measure.map_apply (measurable_pi_iff.mpr (fun k => measurable_pi_apply (σ k))) hm,
    Measure.map_apply (measurable_pi_iff.mpr (fun k => measurable_pi_apply k)) hm] at ha
  exact ha

theorem winRegion_lt (hi : 0 < p i) (hc : c j < c i) :
    (gaussianSpace n (winRegion p c j)).toReal <
      (gaussianSpace n (winRegion p c i)).toReal := by
  have hij : i ≠ j := fun he => hc.ne (congrArg c he.symm)
  let t := min 1 (c i - c j)
  have ht : 0 < t := lt_min zero_lt_one (sub_pos.mpr hc)
  have hle : 0 + t ≤ 1 := by rw [zero_add]; exact min_le_left _ _
  obtain ⟨C, hC, hbound⟩ := strip_probability c hij
  have hpos : 0 < (gaussianSpace n (stripBox c i j 0 t)).toReal :=
    lt_of_lt_of_le (by positivity) (hbound 0 t le_rfl ht hle)
  have hu : swapRegion p c i j ∪ stripBox c i j 0 t ⊆ winRegion p c i :=
    union_subset (swapRegion_subset hi hc) (stripBox_winRegion hi t)
  have h := ENNReal.toReal_mono (measure_ne_top (gaussianSpace n) _) (measure_mono hu)
  rw [measure_union (stripBox_swap_disjoint hi hc (min_le_right _ _))
    (strip_measurable _ _ _ _ _), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    swapRegion_measure] at h
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hpos) h

variable [NeZero n]

theorem winRegion_mass (hr : Active p r) (c : Fin n → ℝ) (i : Fin n) :
    (gaussianSpace n (winRegion p c i)).toReal =
    pickMass (gaussianSpace n) (rule p (fun k x => x k) c) i := by
  unfold pickMass
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [rule_wins (canonical_scores n).2.2 hr c] with x hx
  apply propext
  exact ⟨fun hi => hx.unique hi, fun he => by
    change rule p (fun k x => x k) c x = i at he
    rw [← he]
    exact hx⟩

end Selection
