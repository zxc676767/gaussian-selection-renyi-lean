import Upper17Detect

noncomputable section
open Set Real MeasureTheory Filter
namespace Selection

/-- An input-only stopping rule using lengths of bounded sets.
Its definition refers to no optimizer, separation oracle or root set. -/
def upper17Length (n : ℕ) (α h : ℝ) :=
  orbit11Length (fun t => ¬upper17Bad n α h (2*t))

def upper17Layer (n : ℕ) (α h : ℝ) := ⌈1/upper17Length n α h⌉₊

variable {n : ℕ} {α h δ : ℝ}

theorem upper17_gap_iff :
    δ ≤ upper17Gap n α h ↔ δ ≤ 2 ∧ Upper17Apart n α h δ := by
  constructor
  · intro he
    have hb : BddBelow (upper17Gaps n α h) := ⟨0,fun _ ht => (upper17_gap_pos ht).le⟩
    refine ⟨he.trans (csInf_le hb (Or.inl rfl)),?_⟩
    rintro ⟨k,l⟩ hr u hu v hv hn
    exact he.trans (upper17_gap_le hr hu hv hn)
  rintro ⟨ht,hp⟩
  apply le_csInf (upper17_gap_nonempty _ _ _)
  rintro t (rfl|h')
  · exact ht
  obtain ⟨r,hr⟩ := mem_iUnion.mp h'
  obtain ⟨hrow,u,hu,v,hv,hne,rfl⟩ := mem_iUnion.mp hr
  exact hp r hrow u hu v hv hne

theorem upper17_half (n : ℕ) (α h : ℝ) :
    upper17Gap n α h / 2 ∈ Icc (0:ℝ) 1 := by
  have hlo := (upper17_gap_iff (n := n) (α := α) (h := h) (δ := 0)).mpr
    ⟨by norm_num,fun _ _ _ _ _ _ _ => dist_nonneg⟩
  have hhi := (upper17_gap_iff (n := n) (α := α) (h := h)).mp le_rfl
  constructor <;> linarith only [hlo,hhi.1]

variable [NeZero n]

theorem upper17_length (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    upper17Length n α h = upper17Gap n α h / 2 := by
  let r := upper17Gap n α h / 2
  have hr : r ∈ Icc (0:ℝ) 1 := upper17_half _ _ _
  have he : {t : ℝ | t ∈ Ioo (0:ℝ) 1 ∧ ¬upper17Bad n α h (2*t)} =
      Ioo 0 1 ∩ Ioc 0 r := by
    ext t
    simp only [mem_setOf_eq,mem_inter_iff,mem_Ioc,upper17_good ha hh]
    refine and_congr_right fun ht => ?_
    rw [and_iff_right ht.1]
    have ht' : 2*t ≤ 2 := by linarith only [ht.2]
    have eq := (upper17_gap_iff (n := n) (α := α) (h := h) (δ := 2*t)).trans (and_iff_right ht')
    rw [←eq]
    unfold r
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  have hm : volume (Ioo 0 1 ∩ Ioc 0 r) = ENNReal.ofReal (r-0) := by
    apply le_antisymm
    · rw [←Real.volume_Ioc]
      exact measure_mono inter_subset_right
    rw [←Real.volume_Ioo]
    exact measure_mono (fun t h => ⟨⟨h.1,h.2.trans_le hr.2⟩,h.1,h.2.le⟩)
  rw [upper17Length,orbit11Length,he,integral_indicator_const _
    (measurableSet_Ioo.inter measurableSet_Ioc),smul_eq_mul]
  change (volume (Ioo 0 1 ∩ Ioc 0 r)).toReal * 1 = r
  rw [hm,sub_zero,ENNReal.toReal_ofReal hr.1,mul_one]

end Selection