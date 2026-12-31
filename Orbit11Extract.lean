import Orbit11Hit

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory
variable {F : ℝ → ℝ} {a b x r : ℝ}

theorem orbit11_cut_except {P : ℝ → Prop} (hr : r ∈ Ioo (0:ℝ) 1)
    (hl : ∀ t ∈ Ioo (0:ℝ) 1, t < r → P t)
    (hu : ∀ t ∈ Ioo (0:ℝ) 1, P t → t ≤ r) :
    orbit11Length P = r := by
  refine Eq.trans (b := orbit11Length (fun t => t < r)) ?_
    (orbit11_length_cut hr (fun _ _ => Iff.rfl))
  have hn : ∀ᵐ t : ℝ, t ≠ r := by simp [ae_iff]
  apply integral_congr_ae
  filter_upwards [hn] with t ht
  by_cases h : t ∈ Ioo (0:ℝ) 1
  · have he : P t ↔ t < r := ⟨fun e => (hu t h e).lt_of_ne ht,hl t h⟩
    simp [Set.indicator,h,he]
  simp only [Set.indicator,mem_setOf_eq,h,false_and,if_false]

theorem orbit11_margin_max (hc : ContinuousOn F (Ioo 0 1))
    (ha : 0 ≤ a) (hb : b ≤ 1) (ht : 0 < orbit11Trim F a b) :
    ∃ x ∈ Ioo a b, F x = 0 ∧ ∀ y ∈ Ioo a b, F y = 0 →
      orbit11Margin a b y ≤ orbit11Margin a b x := by
  obtain ⟨u,hu,he⟩ := (orbit11_hit hc ha hb).mp ht
  let r := orbit11Margin a b u
  have hr : 0 < r := (orbit11_margin ha hb hu).1
  let K := Icc (a+r) (b-r)
  have hs : K ⊆ Ioo a b := by
    rintro z ⟨h₁,h₂⟩
    exact ⟨by linarith,by linarith⟩
  have hsub : K ⊆ Ioo (0:ℝ) 1 := fun _ hz => orbit11_interior ha hb (hs hz)
  have hc' : IsCompact (F ⁻¹' {0} ∩ K) := by
    obtain ⟨V,hV,hE⟩ := continuousOn_iff_isClosed.mp (hc.mono hsub) {0} isClosed_singleton
    rw [hE,Set.inter_comm]
    exact isCompact_Icc.inter_right hV
  have hk (x : ℝ) : x ∈ K ↔ r ≤ orbit11Margin a b x := by
    simp only [K,mem_Icc,orbit11Margin,le_min_iff]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]
  have hmem : u ∈ F ⁻¹' {0} ∩ K := ⟨he,(hk u).mpr le_rfl⟩
  have hmc : Continuous (orbit11Margin a b) :=
    (continuous_id.sub continuous_const).min (continuous_const.sub continuous_id)
  obtain ⟨x,hx,hm⟩ := hc'.exists_isMaxOn ⟨u,hmem⟩ hmc.continuousOn
  refine ⟨x,hs hx.2,hx.1,?_⟩
  intro y _ hy
  rcases le_total r (orbit11Margin a b y) with h|h
  · exact isMaxOn_iff.mp hm y ⟨hy,(hk y).mpr h⟩
  exact h.trans ((hk x).mp hx.2)

theorem orbit11_trim_eq (hc : ContinuousOn F (Ioo 0 1))
    (ha : 0 ≤ a) (hb : b ≤ 1) (ht : 0 < orbit11Trim F a b) :
    ∃ x ∈ Ioo a b, F x = 0 ∧ orbit11Trim F a b = orbit11Margin a b x := by
  obtain ⟨x,hx,he,hmax⟩ := orbit11_margin_max hc ha hb ht
  refine ⟨x,hx,he,orbit11_cut_except (orbit11_margin ha hb hx) ?_ ?_⟩
  · exact fun _ _ h => orbit11_gap_of_zero hc ha hb hx he h
  intro t ht' hg
  obtain ⟨y,hy,hz,hd⟩ := orbit11_zero_of_gap hc ha hb ht'.1 hg
  exact hd.trans (hmax y hy hz)

/-- Recover an actual zero in an open interval by testing at most
two explicit points. No isolation or simplicity is required. -/
theorem orbit11_extract (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (ht : 0 < orbit11Trim F a b) :
    let d := orbit11Trim F a b
    a+d ∈ Ioo a b ∧ b-d ∈ Ioo a b ∧ (F (a+d) = 0 ∨ F (b-d) = 0) := by
  obtain ⟨x,⟨hx,hy⟩,he,hd⟩ := orbit11_trim_eq hc ha hb ht
  dsimp only
  rw [hd,orbit11Margin]
  rcases le_total (x-a) (b-x) with h|h
  · rw [min_eq_left h]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,Or.inl (by rwa [show a+(x-a) = x by ring])⟩
  rw [min_eq_right h]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,Or.inr (by rwa [sub_sub_cancel])⟩

end Selection
