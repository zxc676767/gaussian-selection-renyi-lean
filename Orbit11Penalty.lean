import Orbit11Stable
import Orbit11BoxTest
import Orbit11Obstacle

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {j k l m n : ℕ} {vertex : Bool} {a b : ℝ} {q : Orbit11Cube}

open Classical in
/-- Excess of the three-level value above one endpoint. The comparison
row is chosen using the entropy band, independently of the continuous
parameters inside the cube. -/
def orbit11Penalty (l j : ℕ) (vertex : Bool) (a b : ℝ) (k m : ℕ) (q : Orbit11Cube) :=
  if Orbit11Strip false (1+l+1) k 0 m (orbit11BandLevel j vertex (1/2)) then
    max 0 (orbit11Track 1 l 1 (orbit11ParA a b q) (orbit11ParH j vertex q) (orbit11ParU q)
      - orbit11Track k 0 m (orbit11ParA a b q) (orbit11ParH j vertex q) (1/2))
  else 0

def orbit11Excess (l j : ℕ) (vertex : Bool) (a b : ℝ) (q : Orbit11Cube) :=
  ∑ k ∈ Finset.range (1+l+1+1), ∑ m ∈ Finset.range (1+l+1+1),
    orbit11Penalty l j vertex a b k m q

def orbit11Cell (l j : ℕ) (vertex : Bool) (a b : ℝ) :=
  orbit11BoxTest (orbit11Excess l j vertex a b)

theorem orbit11_penalty_nonneg (l j : ℕ) (vertex : Bool) (a b : ℝ) (k m : ℕ)
    (q : Orbit11Cube) : 0 ≤ orbit11Penalty l j vertex a b k m q := by
  unfold orbit11Penalty
  split
  · exact le_max_left _ _
  exact le_rfl

theorem orbit11_excess_iff (B : Orbit11Band (1+l+1) j vertex) (hq : q ∈ orbit11Box 0) :
    orbit11Excess l j vertex a b q ≤ 0 ↔
      Orbit11Benchmark (1+l+1) (orbit11ParA a b q) (orbit11ParH j vertex q)
        (orbit11Track 1 l 1 (orbit11ParA a b q) (orbit11ParH j vertex q) (orbit11ParU q)) := by
  have hu := (orbit11_box_coords.mp hq).2.1
  have hm : (1:ℝ)/2 ∈ Ioo (0:ℝ) 1 := by norm_num
  constructor
  · intro he k m S
    have hn := S.1
    have h₁ : k ∈ Finset.range (1+l+1+1) := Finset.mem_range.mpr (by omega)
    have h₂ : m ∈ Finset.range (1+l+1+1) := Finset.mem_range.mpr (by omega)
    have h₃ : orbit11Penalty l j vertex a b k m q ≤ orbit11Excess l j vertex a b q := by
      unfold orbit11Excess
      refine le_trans ?_ (Finset.single_le_sum
        (fun i _ => Finset.sum_nonneg (fun r _ => orbit11_penalty_nonneg l j vertex a b i r q)) h₁)
      exact Finset.single_le_sum (fun r _ => orbit11_penalty_nonneg l j vertex a b k r q) h₂
    have hh := h₃.trans he
    rw [orbit11Penalty,if_pos (B.stable hu hm S)] at hh
    exact sub_nonpos.mp ((le_max_right _ _).trans hh)
  intro hb
  apply Finset.sum_nonpos
  intro k _
  apply Finset.sum_nonpos
  intro m _
  unfold orbit11Penalty
  split
  next h => exact max_le le_rfl (sub_nonpos.mpr (hb k m (B.stable hm hu h)))
  exact le_rfl

end Selection
