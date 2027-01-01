import Upper17Chart
import Mathlib.Topology.DerivedSet

noncomputable section
open Set Filter
open scoped Topology
namespace Selection

def upper17Curve (P W : Upper17Plane → ℝ) (a b : ℝ) : Set Upper17Plane :=
  {z | 0 < z.2 ∧ P z = a ∧ W z = b}

def upper17Window (P W : Upper17Plane → ℝ) (a b : ℝ) : Set Upper17Plane :=
  {z | z.1 ∈ Icc (0:ℝ) 1 ∧ z ∈ upper17Curve P W a b}

def Upper17Regular (P W : Upper17Plane → ℝ) (z : Upper17Plane) : Prop :=
  AnalyticAt ℝ P z ∧ AnalyticAt ℝ W z ∧ fderiv ℝ P z (0,1) ≠ 0

variable {P W : Upper17Plane → ℝ} {a b : ℝ} {z : Upper17Plane}

theorem upper17_branch (hr : Upper17Regular P W z)
    (hz : z ∈ upper17Window P W a b) (hc : z ∈ derivedSet (upper17Window P W a b)) :
    ∃ g : ℝ → Upper17Plane, ∀ᶠ t in 𝓝 z.1,
      ContinuousAt g t ∧ (g t).1 = t ∧ g t ∈ upper17Curve P W a b := by
  obtain ⟨hp,hw,hd⟩ := hr
  obtain ⟨g,hg,h₀,h₁,h₂⟩ := upper17_chart hp hd
  have hW : AnalyticAt ℝ (W ∘ g) z.1 :=
    (show AnalyticAt ℝ W (g z.1) by rwa [h₀]).comp hg
  have he : ∀ᶠ t in 𝓝 z.1, (W ∘ g) t = b := by
    rcases hW.eventually_eq_or_eventually_ne (analyticAt_const (v := b)) with hh|hh
    · exact hh
    rw [eventually_nhdsWithin_iff] at hh
    have ht := (continuous_fst.continuousAt (x := z)).eventually hh
    have hf := (accPt_iff_frequently z _).mp hc
    obtain ⟨y,⟨hne,hy⟩,hY,hN⟩ := (hf.and_eventually (h₂.and ht)).exists
    have H := hY (hy.2.2.1.trans hz.2.2.1.symm)
    have hn : y.1 ≠ z.1 := fun e => hne (H.symm.trans ((congrArg g e).trans h₀))
    exact (hN hn (by change W (g y.1) = b; rw [H,hy.2.2.2])).elim
  have hpos : 0 < (g z.1).2 := h₀.symm ▸ hz.2.1
  refine ⟨g,?_⟩
  filter_upwards [hg.eventually_analyticAt,h₁,he,
    hg.continuousAt.snd.eventually (lt_mem_nhds hpos)] with t ht h h' hp'
  exact ⟨ht.continuousAt,h.1,hp',h.2.trans hz.2.2.1,h'⟩

end Selection