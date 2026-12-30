import Arc10Value
import Arc10Corners
import Arc10Box

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def Arc10Strip (p h d e V A u : ℝ) : Prop :=
  arc10J p h A u < 0 ∧ 0 < arc10J p h A (u+0.01) ∧
    arc10J p h A h < arc10J p h A u ∧ Arc10Corners d e u V (arc10Test p h A u)

def Arc10Tests (p h X V Y A B u v : ℝ) : Prop :=
  0 < arc10I X univ (arc10Score h) ∧ 0 < arc10I 0 (Ioi V) (arc10Score h) ∧
    Arc10Strip p h 0 Y V A u ∧ Arc10Strip p h Y X V B v

def Arc10Range (p h : ℝ) : Prop :=
  ∀ x S C, Slide10Ray S → 0 < C → Cap10Law x (slide10Ray S C) →
    cap10M x (slide10Ray S C) ∈ Icc p h → cap10D x (slide10Ray S C) < 0

theorem arc10_strip {x C : ℝ} {S : Set ℝ} (hw : Cap10Law x (slide10Ray S C))
    {p h d e V A u : ℝ} (hc : 0 < C) (hp : 0 < p) (ha : 0 ≤ A)
    (hm : cap10M x (slide10Ray S C) ∈ Icc p h) (hs : Slide10Ray S)
    (hd : 0 ≤ d) (hx : x ∈ Icc d e) (hu : u < V) (hv : V < h) (hh : u+0.01 < h)
    (hb : Ioi V ⊆ S) (ht : Arc10Strip p h d e V A u) :
    cap10D x (slide10Ray S C) < 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := ht
  apply arc10_cubic hw hc hp ha hm h1
  refine arc10_corners (f := arc10Test p h A u) hd hx hu (arc10_pg _ _ _) ?_ h4 hs hb
  refine ⟨(arc10_pg _ _ _).1,osc9_shape _ _ _ (neg_nonpos.mpr ha),?_,osc9_limit _ _ _,
    u+0.01,h,by linarith,hh,hv,?_,?_⟩
  · change arc10Test p h A u u = 0
    rw [arc10_eval,sub_self]
  · change 0 < arc10Test p h A u (u+0.01)
    rw [arc10_eval]
    exact sub_pos.mpr (h1.trans h2)
  change arc10Test p h A u h < 0
  rw [arc10_eval]
  exact sub_neg.mpr h3

theorem arc10_row (p h X V Y A B u v : ℝ)
    (hk : 0 < p ∧ 0 ≤ X ∧ 0 ≤ Y ∧ 0 ≤ A ∧ 0 ≤ B ∧ u < V ∧ v < V ∧
      V < h ∧ u+0.01 < h ∧ v+0.01 < h)
    (ht : Arc10Tests p h X V Y A B u v) : Arc10Range p h := by
  intro x S C hs hc hw hm
  obtain ⟨hp,hx,hy,ha,hb,hu,hv,hh,hu',hv'⟩ := hk
  obtain ⟨hi,hj,ht,ht'⟩ := ht
  obtain ⟨hb1,hb2⟩ := arc10_box hs hc hw hm.2 hx hi hj
  rcases le_total x Y with he|he
  · exact arc10_strip hw hc hp ha hm hs le_rfl ⟨hw.offset,he⟩ hu hh hu' hb2 ht
  exact arc10_strip hw hc hp hb hm hs hy ⟨he,hb1.le⟩ hv hh hv' hb2 ht'

theorem arc10_join {p q h : ℝ} (hl : Arc10Range p q) (hr : Arc10Range q h) :
    Arc10Range p h := by
  intro x S C hs hc hw hm
  rcases le_total (cap10M x (slide10Ray S C)) q with ht|ht
  · exact hl x S C hs hc hw ⟨hm.1,ht⟩
  exact hr x S C hs hc hw ⟨ht,hm.2⟩

end Selection
