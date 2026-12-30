import Arc10Trans
import Arc10Pattern

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def Arc10Corners (d e u V : ℝ) (f : ℝ → ℝ) : Prop :=
  arc10I d (Ioi u) f < 0 ∧ arc10I e (Ioi u) f < 0 ∧
  arc10I d (Ioi V) f < 0 ∧ arc10I e (Ioi V) f < 0

theorem arc10_corners {d x e u V : ℝ} (hd : 0 ≤ d) (hx : x ∈ Icc d e) (hu : u < V)
    {f : ℝ → ℝ} (hf : Pg9 f) (hp : Arc10Pattern f u V) (hc : Arc10Corners d e u V f)
    {S : Set ℝ} (hs : Slide10Ray S) (hv : Ioi V ⊆ S) : arc10I x S f < 0 := by
  obtain ⟨hl,b,c,hbc,hv',hi,hj⟩ := hp.partition
  have hm : MeasurableSet S := by
    rcases hs with rfl|⟨a,_,rfl⟩
    · exact MeasurableSet.univ
    exact measurableSet_Ioi
  have hx' := hd.trans hx.1
  by_cases h : Ioi b ⊆ S
  · apply lt_of_le_of_lt _ (arc10_translate hd hx hbc hf hi hj hc.1 hc.2.1)
    apply arc10_cut hx' hf hm measurableSet_Ioi
    · intro t _ ht
      rcases (le_of_not_gt (show ¬ u < t from ht)).eq_or_lt with he|he
      · exact (congrArg f he).le.trans hp.root.le
      exact hl _ he
    intro t ht ht'
    exact hj _ ht (fun ht => ht' (h ht.1))
  have hz : ∀ t ∈ S, b < t := by
    intro t ht
    by_contra! hh
    apply h
    intro r hr
    rcases hs with he|⟨a,_,he⟩
    · rw [he]; exact mem_univ _
    rw [he] at ht ⊢
    exact (mem_Ioi.mp ht).trans (hh.trans_lt (mem_Ioi.mp hr))
  have ht : ∀ t ∈ Ioi V, t ∉ Ioo b c → 0 ≤ f t :=
    fun t ht => hj t (mem_Ioi.mpr (hu.trans ht))
  apply lt_of_le_of_lt _ (arc10_translate hd hx hbc hf hi ht hc.2.2.1 hc.2.2.2)
  apply arc10_cut hx' hf hm measurableSet_Ioi
  · intro t h1 h2
    exact (hi t ⟨hz t h1,(le_of_not_gt (show ¬ V < t from h2)).trans_lt hv'⟩).le
  exact fun _ ht hs => (hs (hv ht)).elim

end Selection
