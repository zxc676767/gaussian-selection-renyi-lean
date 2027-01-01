import Cut18Rank

/-! A single finite-dimensional cut attains the supremum over all
finite dimensions, support thresholds and admissible widths. -/
noncomputable section
open Real Set
namespace Selection

def Cut18Bounds (c : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n] (k : ℕ), 2 ≤ k → k < n →
    ∀ w ∈ Icc 0 (orbit11UniformWidth k), orbit12Cut n k w ≤ c

variable {d : ℕ} [NeZero d] {a : ℝ}

theorem cut18_peak (hd : 3 ≤ d) :
    ∃ j, 2 ≤ j ∧ j < d ∧ ∃ z ∈ Icc 0 (orbit11UniformWidth j),
      ∀ k, 2 ≤ k → k < d → ∀ w ∈ Icc 0 (orbit11UniformWidth k),
        orbit12Cut d k w ≤ orbit12Cut d j z := by
  let S := Finset.Ico 2 d
  have hn : S.Nonempty := ⟨2,Finset.mem_Ico.mpr ⟨le_rfl,hd⟩⟩
  have he (k : ℕ) (hk : k ∈ S) : ∃ z ∈ Icc 0 (orbit11UniformWidth k),
      IsMaxOn (orbit12Cut d k) (Icc 0 (orbit11UniformWidth k)) z := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hk
    have hp : 0 < k := by omega
    obtain ⟨hu,_,hw,_⟩ := orbit12_uniform (by norm_num : (1:ℝ) < 2) hp h₂.le
    exact isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr ((orbit12_nonneg hu).trans_eq hw))
      (orbit12_cut_continuous hp h₂.le)
  choose! z hz hm using he
  obtain ⟨j,hj,ht⟩ := Finset.exists_max_image S (fun k => orbit12Cut d k (z k)) hn
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
  refine ⟨j,hj₁,hj₂,z j,hz j hj,?_⟩
  intro k h₁ h₂ w hw
  have hmem : k ∈ S := Finset.mem_Ico.mpr ⟨h₁,h₂⟩
  exact (isMaxOn_iff.mp (hm k hmem) w hw).trans (ht k hmem)

theorem cut18_dominate (ha : 1 < a) (hd : 3 ≤ d) (hr : cut18Dim a ≤ d) :
    ∃ j, 2 ≤ j ∧ j < d ∧ ∃ z ∈ Icc 0 (orbit11UniformWidth j),
      Cut18Bounds (max a (orbit12Cut d j z)) ∧
      ∀ k, 2 ≤ k → k < d → ∀ w ∈ Icc 0 (orbit11UniformWidth k),
        orbit12Cut d k w ≤ orbit12Cut d j z := by
  obtain ⟨j,hj,hjd,z,hz,hmax⟩ := cut18_peak hd
  refine ⟨j,hj,hjd,z,hz,?_,hmax⟩
  intro n inst k h₂ hkn w hw
  have hk : 0 < k := by omega
  rcases le_total n d with h|h
  · have hle : orbit12Cut n k w ≤ orbit12Cut d k w := by
      rw [orbit12_update hk hkn.le h hw]
      exact le_max_left _ _
    exact le_max_of_le_right (hle.trans (hmax k h₂ (hkn.trans_le h) w hw))
  rcases le_total (orbit12Cut n k w) a with hl|hl
  · exact le_max_of_le_left hl
  obtain ⟨hkd,heq⟩ := cut18_reduce hk hkn.le h hw ha hr hl
  exact le_max_of_le_right (heq.trans_le (hmax k h₂ hkd w hw))

/-- Attainment requires no compactness assumption on the disjoint union
of the dimension-dependent domains. -/
theorem cut18_attained :
    ∃ (d : ℕ) (inst : NeZero d) (j : ℕ), 2 ≤ j ∧ j < d ∧
      ∃ z ∈ Icc 0 (orbit11UniformWidth j),
        Cut18Bounds (@orbit12Cut d j inst z) ∧ @orbit12Cut d j inst z < triadOrder := by
  by_cases h : Cut18Bounds 1
  · obtain ⟨j,hj,hjd,z,hz,_⟩ := cut18_peak (d := 3) (by decide)
    have hk : 0 < j := by omega
    refine ⟨3,inferInstance,j,hj,hjd,z,hz,?_,cut18_strict hk hjd.le hz⟩
    intro n inst k h₂ hkn w hw
    exact (h n k h₂ hkn w hw).trans (orbit12_cut_bounds hk hjd.le hz.2).1
  unfold Cut18Bounds at h
  push_neg at h
  obtain ⟨n,inst,k,hk,hkn,w,hw,hc⟩ := h
  let a := orbit12Cut n k w
  let d := max 3 (cut18Dim a)
  have hd : 3 ≤ d := le_max_left _ _
  have hr : cut18Dim a ≤ d := le_max_right _ _
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨j,hj,hjd,z,hz,hcap,hmax⟩ := cut18_dominate (a := a) hc hd hr
  have he : a ≤ orbit12Cut d j z := by
    rcases le_total n d with hnd|hnd
    · have hle : orbit12Cut n k w ≤ orbit12Cut d k w := by
        rw [orbit12_update (by omega : 0 < k) hkn.le hnd hw]
        exact le_max_left _ _
      exact hle.trans (hmax k hk (hkn.trans_le hnd) w hw)
    obtain ⟨hkd,heq⟩ := cut18_reduce (by omega : 0 < k) hkn.le hnd hw hc hr le_rfl
    exact heq.trans_le (hmax k hk hkd w hw)
  rw [max_eq_right he] at hcap
  exact ⟨d,inferInstance,j,hj,hjd,z,hz,hcap,cut18_strict (by omega) hjd.le hz⟩

end Selection
