import Orbit11Sweep

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def Orbit11TwoOn (s : Set ℝ) : Prop :=
  ∀ α ∈ s, ∀ (n : ℕ) [NeZero n], ∀ (p : Fin n → ℝ) (h : ℝ),
    Law p → entropy α p = h →
      IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p →
      (positiveMasses p).card ≤ 2

theorem orbit11_two_no_obstacle (s : Set ℝ) :
    Orbit11TwoOn s ↔ ¬∃ α ∈ s, ∃ h, Orbit11Obstacle α h := by
  constructor
  · rintro hall ⟨α,ha,h,n,hn,p,⟨hp,he,hm⟩,hc⟩
    letI := hn
    exact hc.not_le (hall α ha n p h hp he hm)
  intro he α ha n hn p h hp ht hm
  exact le_of_not_gt fun h3 => he ⟨α,ha,h,n,hn,p,⟨hp,ht,hm⟩,h3⟩

theorem orbit11_cell_nonneg (l j : ℕ) (vertex : Bool) (a b : ℝ) :
    0 ≤ orbit11Cell l j vertex a b := by
  unfold orbit11Cell orbit11BoxTest orbit11Length
  apply MeasureTheory.integral_nonneg
  intro x
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- The unresolved middle-order assertion is equivalent to three
scalar equalities. The middle expression tests the entropy anchor. -/
theorem orbit11_middle_two_iff :
    Orbit11TwoOn (Icc 1.1 1.25) ↔
      orbit11Cell 1 1 false 1.1 1.25 = 0 ∧
      orbit11Cell 1 2 true 1.1 1.25 = 0 ∧
      orbit11Cell 1 2 false 1.1 1.25 = 0 := by
  rw [orbit11_two_no_obstacle,orbit11_middle_cells,not_or,not_or]
  have he (l j : ℕ) (v : Bool) (a b : ℝ) :
      (¬0 < orbit11Cell l j v a b) ↔ orbit11Cell l j v a b = 0 :=
    ⟨fun h => le_antisymm (le_of_not_gt h) (orbit11_cell_nonneg _ _ _ _ _),
      fun h => fun hx => hx.ne h.symm⟩
  simp only [he]

theorem orbit11_all_two_iff :
    Orbit11TwoOn (Ioi 1) ↔
      ∀ l : ℕ, 0 < l → 1+l+1 ≤ 1+rankN 10 →
        ∀ j vertex, Orbit11Band (1+l+1) j vertex →
          orbit11Cell l j vertex (1+1/70) (1+7/17) = 0 := by
  rw [orbit11_two_no_obstacle]
  change (¬∃ α > 1, ∃ h, Orbit11Obstacle α h) ↔ _
  rw [orbit11_all_cells]
  constructor
  · intro hn l hl hcap j vertex B
    exact le_antisymm (le_of_not_gt fun h => hn ⟨l,hl,hcap,j,vertex,B,h⟩)
      (orbit11_cell_nonneg _ _ _ _ _)
  rintro hall ⟨l,hl,hcap,j,vertex,B,h⟩
  rw [hall l hl hcap j vertex B] at h
  exact lt_irrefl _ h

end Selection
