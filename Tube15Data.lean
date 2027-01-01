import Tube15Bounds
import Ties15Tube
import Ties15Real

noncomputable section
open Set
namespace Selection

/-- Quantities needed on a single complex slice. The two incident edges
are e, f. The opposite edge g does not enter their sum. -/
def Data15Row (t : ℝ) (u g D : ℂ) :=
  ∃ (p e f : ℂ) (b : ℝ) (m : ℕ), 4 ≤ m ∧ u^m = p ∧ ‖p‖ ≤ 2 ∧
    b/3 < ‖p‖ ∧ ‖e‖ ≤ 1 ∧ ‖g‖ ≤ 1 ∧ ‖e‖+‖f‖ ≤ 10*b ∧
    p*D = (t:ℂ)*(e*f+f*g+g*e)*u

theorem Data15Row.bound {t : ℝ} {u g D : ℂ} (h : Data15Row t u g D)
    (ht : 0 ≤ t) (ht' : t ≤ 1/4) :
    ‖u‖ ≤ 1.3 ∧ ‖g‖ ≤ 25 ∧ ‖D‖ ≤ 215 := by
  obtain ⟨p,e,f,b,m,hm,he,hn,hp,he',hg,hs,hd⟩ := h
  have hu := tube15_root hm he hn
  have hl := tube15_deriv hp hu he' hg hs ht ht' hd
  exact ⟨hu,by linarith only [hg],by linarith only [hl]⟩

structure Data15 (t : ℝ) (a : Space15 → Disk12Data) : Prop where
  entries : Entries15 tube15 a
  splits : Jets15 tube15 a
  real : ∀ x ∈ Icc (-0.25:ℝ) 2.25, ∀ y ∈ Icc (-0.25:ℝ) 4.25,
    a (x,y) = trace15 x y t
  row : ∀ p ∈ tube15, ∀ i, Data15Row t ((a p).u i) ((a p).g i) ((a p).d i)

theorem data15_extension (h : ∀ d, ∃ a, Data15 (node12Order d) a) : Node12Analytic := by
  intro d
  obtain ⟨a,ha⟩ := h d
  have ht : 0 ≤ node12Order d ∧ node12Order d ≤ 1/4 := by
    cases d <;> norm_num [node12Order]
  apply ha.splits.chart tube15_cover ha.entries.numerator
  · intro p hp
    have hh := fun i => (ha.row p hp i).bound ht.1 ht.2
    exact ⟨fun i => (hh i).1,fun i => (hh i).2.1,fun i => (hh i).2.2⟩
  intro x hx y hy hn
  change disk12HN x y (a (x,y)) = _
  rw [ha.real x hx y hy]
  exact trace15_clear _ hn

end Selection
