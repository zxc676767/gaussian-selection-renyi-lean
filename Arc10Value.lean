import Arc10Int
import MomentComparison

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem arc10_pg (a b c : ℝ) : Pg9 (osc9F a b c) := by
  unfold osc9F
  exact ((pg9_R.add (Pg9.cn _)).add ((Pg9.cn _).mul pg9_L)).add ((Pg9.cn _).mul pg9_Q)

theorem arc10_identity {x : ℝ} {p : ℝ → ℝ} (h : Cap10Law x p) (a b c : ℝ) :
    cap10Int x p (osc9F a b c) =
      cap10Int x p wr9R+a+b*cap10M x p+c*cap10Int x p millsQ := by
  letI := h.prob
  have hr := pg9_R.integral h.offset h.mono h.nn h.bdd
  have hl := pg9_L.integral h.offset h.mono h.nn h.bdd
  have hq := pg9_Q.integral h.offset h.mono h.nn h.bdd
  rw [← cap10_convert _ h.mono h.nn]
  unfold osc9F
  have hi := hr.add'' (integrable_const a)
  rw [integral_add (hi.add'' (hl.const_mul b)) (hq.const_mul c),integral_add hi (hl.const_mul b),
    integral_add hr (integrable_const a),integral_mul_left,integral_mul_left,
    cap10_convert _ h.mono h.nn wr9R,cap10_convert _ h.mono h.nn millsL,cap10_convert _ h.mono h.nn millsQ]
  simp [cap10M]

def arc10B (p h A : ℝ) := ((h+A)^2+p*(p+h+2*A))/8
def arc10C (p h A : ℝ) := p*h*(p+h+2*A)/8
def arc10J (p h A t : ℝ) := osc9F (-(arc10C p h A)) (arc10B p h A) (-A) t
def arc10Test (p h A u : ℝ) :=
  osc9F (-(arc10C p h A)-arc10J p h A u) (arc10B p h A) (-A)

theorem arc10_eval (p h A u t : ℝ) :
    arc10Test p h A u t = arc10J p h A t-arc10J p h A u := by
  unfold arc10Test arc10J osc9F
  ring

theorem arc10_cubic {x C : ℝ} {S : Set ℝ} (hw : Cap10Law x (slide10Ray S C))
    {p h A u : ℝ} (hc : 0 < C) (hp : 0 < p) (ha : 0 ≤ A)
    (hm : cap10M x (slide10Ray S C) ∈ Icc p h)
    (hu : arc10J p h A u < 0) (hi : arc10I x S (arc10Test p h A u) < 0) :
    cap10D x (slide10Ray S C) < 0 := by
  have ht := mul_neg_of_pos_of_neg hc hi
  rw [← arc10_scale,arc10Test,arc10_identity hw] at ht
  unfold cap10D osc9D
  apply Profiles.cubicBound _ p h A _ _ hp ha hm.1 hm.2
  unfold arc10B arc10C at ht
  linarith only [ht,hu]

end Selection
