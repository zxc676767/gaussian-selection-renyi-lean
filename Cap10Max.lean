import Cap10Compact
import Cap10Base
import Cap10Opt

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def Cap10Best (x : ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ y q, Cap10Law y q → cap10D y q ≤ cap10D x p

theorem cap10_global : ∃ x p, Cap10Law x p ∧ Cap10Best x p := by
  obtain ⟨x,_,p,hp,h⟩ := cap10_attained isClosed_univ (mem_univ _) cap10_normal
  exact ⟨x,p,hp,fun y => h y (mem_univ _)⟩

theorem cap10_global_power : ∃ x p, Cap10Law x p ∧ Cap10Best x p ∧ Cap10Power x p := by
  obtain ⟨x,p,hp,h⟩ := cap10_global
  exact ⟨x,p,hp,h,cap10_power hp (h x)⟩

theorem cap10_fixed {x : ℝ} {p : ℝ → ℝ} (hp : Cap10Law x p) :
    ∃ q : ℝ → ℝ, Cap10Law x q ∧ Cap10Power x q ∧
      ∀ r, Cap10Law x r → cap10D x r ≤ cap10D x q := by
  obtain ⟨y,hy,q,hq,h⟩ := cap10_attained isClosed_singleton (mem_singleton x) hp
  obtain rfl := mem_singleton_iff.mp hy
  exact ⟨q,hq,cap10_power hq (h _ (mem_singleton _)),h _ (mem_singleton _)⟩

theorem cap10_affine {x : ℝ} {p : ℝ → ℝ} (h : Cap10Law x p) (hb : Cap10Best x p) :
    ∃ k d : ℝ, 0 ≤ k ∧ ∀ t, cap10Free p t → log (p t) = k*osc9Z x t+d := by
  letI := h.prob
  obtain ⟨f,hl,hf⟩ := cap10_shape h.bend
  obtain ⟨k,d,hk,hd⟩ := act9_affine h.offset h.mono h.bdd h.nn
    (cap10_convert x h.mono h.nn millsL) (cap10_convert x h.mono h.nn millsQ)
    (cap10_convert x h.mono h.nn wr9R) h.cap hf (hf.continuousOn (mix9_open x p))
    (mix9_incr h.mono hl) (fun _ hz => hz) (cap10_win h hl (hb x))
  exact ⟨k,d,hk,fun t ht => (hl t ht).trans (hd _ ⟨t,rfl,ht⟩)⟩

end Selection
