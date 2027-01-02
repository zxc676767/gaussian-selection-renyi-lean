import Run18PhaseOrderResult

/-! A strict sign test inside an open interval also separates the two endpoint levels. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F G W g : ℝ → ℝ} {a b x z : ℝ} {upper : Bool}
open MeasureTheory
variable {v y : ℝ}

theorem phasehalf18_closure (huv : u < v) (hu : ContinuousAt W u) (hv : ContinuousAt W v)
    (hm : StrictMonoOn W (Ioo u v)) : W u < W v := by
  obtain ⟨a,hua,hav⟩ := exists_between huv
  obtain ⟨b,hab,hbv⟩ := exists_between hav
  have ha : a ∈ Ioo u v := ⟨hua,hav⟩
  have hb : b ∈ Ioo u v := ⟨hua.trans hab,hbv⟩
  have h₁ : W u ≤ W a := by
    apply le_of_tendsto (hu.continuousWithinAt (s:=Ioi u))
    filter_upwards [Ioo_mem_nhdsGT hua] with t ht
    exact (hm ⟨ht.1,ht.2.trans hav⟩ ha ht.2).le
  have h₂ : W b ≤ W v := by
    apply ge_of_tendsto (hv.continuousWithinAt (s:=Iio v))
    filter_upwards [Ioo_mem_nhdsLT hbv] with t ht
    exact (hm hb ⟨hb.1.trans ht.1,ht.2⟩ ht.1).le
  exact h₁.trans_lt ((hm ha hb hab).trans_le h₂)

theorem phasehalf18_separate (huv : u < v) (hu : ContinuousAt W u) (hv : ContinuousAt W v)
    (hm : StrictMonoOn W (Ioo u v) ∨ StrictAntiOn W (Ioo u v)) : W u ≠ W v := by
  rcases hm with hp|hn
  · exact (phasehalf18_closure huv hu hv hp).ne
  have h : StrictMonoOn (fun x => -W x) (Ioo u v) :=
    fun _ hx _ hy hxy => neg_lt_neg (hn hx hy hxy)
  exact (neg_lt_neg_iff.mp (phasehalf18_closure (W:=fun x => -W x) huv hu.neg hv.neg h)).ne'

end Selection
