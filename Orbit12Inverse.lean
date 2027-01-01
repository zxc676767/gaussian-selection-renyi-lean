import Orbit12Profile
import List12Decision

/-! Fixed-width classification by one additional scalar integral. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {α w h : ℝ} {upper : Bool} {p : Fin n → ℝ}

/-- No extraction of a root is needed, even at the top or bottom width. -/
def orbit12Inverse (upper : Bool) (n : ℕ) (α w : ℝ) :=
  ∫ t, {t : ℝ | t ∈ Ioo 0 (log n) ∧ orbit11Answer upper n α t < w}.indicator
    (fun _ => (1:ℝ)) t

theorem orbit12_left (upper : Bool) (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    orbit12Inverse upper n α (orbit11Answer upper n α h) = h := by
  let F := orbit11Answer upper n α
  have he : {t : ℝ | t ∈ Ioo 0 (log n) ∧ F t < F h} = Ioo 0 h := by
    ext t
    constructor
    · rintro ⟨ht,hle⟩
      exact ⟨ht.1,((orbit12_order n upper ha).lt_iff_lt (Ioo_subset_Icc_self ht) hh).mp hle⟩
    intro ht
    have hv : t ∈ Ioo 0 (log n) := ⟨ht.1,ht.2.trans_le hh.2⟩
    exact ⟨hv,orbit12_order n upper ha (Ioo_subset_Icc_self hv) hh ht.2⟩
  unfold F at he
  rw [orbit12Inverse,he,integral_indicator_const _ measurableSet_Ioo,smul_eq_mul]
  change (volume (Ioo 0 h)).toReal * 1 = h
  rw [Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hh.1,mul_one]

theorem Orbit12Winner.level (ha : 1 < α) (ho : Orbit12Winner upper α w p) :
    orbit12Inverse upper n α w = entropy α p := by
  obtain ⟨hw,hq⟩ := (orbit12_dual ha).mp ho
  have hh : entropy α p ∈ Icc 0 (log n) := ⟨entropy_nonneg ho.1 ha,entropy_le_log ho.1 ha⟩
  rw [←hw,←hq.width12 ha,orbit12_left upper ha hh]

theorem orbit12_right (upper : Bool) (ha : 1 < α) (hw : w ∈ Icc 0 (orbit12Top n)) :
    orbit12Inverse upper n α w ∈ Icc 0 (log n) ∧
      orbit11Answer upper n α (orbit12Inverse upper n α w) = w := by
  obtain ⟨p,ho⟩ := orbit12_attained upper ha hw
  rw [ho.level ha]
  exact ⟨⟨entropy_nonneg ho.1 ha,entropy_le_log ho.1 ha⟩,
    (((orbit12_dual ha).mp ho).2.width12 ha).trans ho.2.1⟩

theorem orbit12_fixed (ha : 1 < α) (hw : w ∈ Icc 0 (orbit12Top n)) :
    Orbit12Winner upper α w p ↔ Orbit11Opt upper α (orbit12Inverse upper n α w) p := by
  constructor
  · intro ho
    rw [ho.level ha]
    exact ((orbit12_dual ha).mp ho).2
  intro ho
  apply (orbit12_dual ha).mpr
  exact ⟨(ho.width12 ha).symm.trans (orbit12_right upper ha hw).2,by rw [ho.2.1];exact ho⟩

theorem orbit12_max_entropy (ha : 1 < α) (hw : w ∈ Icc 0 (orbit12Top n)) :
    Orbit12Winner false α w p ↔ List12Decision α (orbit12Inverse false n α w) p := by
  rw [orbit12_fixed ha hw,list12_decision_iff ha]

theorem orbit12_min_entropy (ha : 1 < α) (hw : w ∈ Icc 0 (orbit12Top n)) :
    Orbit12Winner true α w p ↔
      let h := orbit12Inverse true n α w
      ∃ k l m, ∃ S : Orbit11Strip true n k l m h, ∃ u ∈ Ioo (0:ℝ) 1,
        orbit11Track k l m α h u = w ∧
        ∃ σ : Equiv.Perm (Fin n), p = orbit11Point α h u S.1 ∘ σ := by
  dsimp only
  rw [orbit12_fixed ha hw,orbit11_opt_iff ha,(orbit12_right true ha hw).2]

theorem orbit12_max_entropy_sizes (ha : 1 < α) (hw : w ∈ Icc 0 (orbit12Top n)) {r : ℕ} :
    (∃ p : Fin n → ℝ, Orbit12Winner false α w p ∧ (positiveSupport p).card = r) ↔
    List12Win n α (orbit12Inverse false n α w) r := by
  simp only [orbit12_fixed ha hw,list12_win_iff ha]

end Selection
