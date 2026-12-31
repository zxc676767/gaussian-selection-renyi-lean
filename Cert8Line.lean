import Cert8Jobs
import Cert8Scalar
import Cert8Target

/-! The interval calculation for any one of the 11904 nodes suffices
for its exact cosine-fit residual estimate. -/
noncomputable section
open Real
namespace Selection

def cert8CutL (a : Option ℕ) (b : Cert8Box) : Cert8Box := match a with
  | none => 0
  | some k => cert8BoxL (cert8BoxSub (cert8Z k) b)

def cert8CutQ (a : Option ℕ) (b : Cert8Box) : Cert8Box := match a with
  | none => 0
  | some k => cert8BoxQ (cert8BoxSub (cert8Z k) b)

theorem cert8_cuts (a : Option ℕ) {Y : Cert8Box} {y : ℝ} (hy : Cert8In Y y) :
    Cert8In (cert8CutL a Y) (zoneCutU (a.map zoneZ) y) ∧
    Cert8In (cert8CutQ a Y) (gridFixedCutQ (a.map zoneZ) y) := by
  cases a with
  | none => exact ⟨cert8_box_zero,cert8_box_zero⟩
  | some k =>
    have h := (cert8_Z k).sub hy
    exact ⟨h.millsL,h.millsQ⟩

def cert8Line (w : Cert8Weights) (r : Option ℕ × ℕ) (Y : Cert8Box) : Cert8Box :=
  let k := r.1.getD 0
  let u := cert8CutL r.1 Y
  let q := cert8CutQ r.1 Y
  let F := cert8BoxF w k Y
  let d := cert8BoxSub (cert8BoxM w k Y) (cert8BoxMul u F)
  let z := cert8BoxSub (cert8BoxR w k Y) (cert8BoxMul q F)
  cert8BoxScalar Y d z u q (cert8BoxF w r.2 Y) (cert8BoxM w r.2 Y)

theorem cert8_line {w : Cert8Weights} (hw : Cert8WeightSpec w)
    {r : Option ℕ × ℕ} (ha : r.1.getD 0 ≤ 55) (hb : r.2 ≤ 55)
    {Y : Cert8Box} {y : ℝ} (h : |y| ≤ 3) (hy : Cert8In Y y) :
    Cert8In (cert8Line w r Y) (gridFixedValue (cert8LineJob r) y) := by
  have h1 := cert8_tick_start ha
  rw [← cert8_cut_tick] at h1
  obtain ⟨hF,hM,hQ⟩ := cert8_moments hw h1 hy
  obtain ⟨hf,hm,_⟩ := cert8_moments hw (cert8_tick_start hb) hy
  obtain ⟨hu,hq⟩ := cert8_cuts r.1 hy
  rw [cert8LineJob,gridFixedValue]
  exact cert8_box_scalar h hy (hM.sub (hu.mul hF)) (hQ.sub (hq.mul hF)) hu hq hf hm

def cert8LineTest (w : Cert8Weights) (i : Fin 31) (j : Fin 384) : Bool :=
  cert8Within (cert8Line w (cert8CodeAt i) (cert8AngleBox j.val)) (cert8Target i j.val)

theorem cert8_line_node {w : Cert8Weights} (hw : Cert8WeightSpec w)
    (i : Fin 31) (j : Fin 384) (h : cert8LineTest w i j = true) :
    Cert8TightNode i j := by
  apply cert8_node_close i j _ h
  rw [gridFixedTable,cert8_job]
  apply cert8_line hw (cert8_end_bounds i).1 (cert8_end_bounds i).2 _ (cert8_angle_box _)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
  exact mul_le_of_le_one_right (by norm_num) (abs_cos_le_one _)

theorem cert8_line_rows {w : Cert8Weights} (hw : Cert8WeightSpec w)
    (h : ∀ i j, cert8LineTest w i j = true) : zoneCoeff31 :=
  cert8_original fun i j => cert8_line_node hw i j (h i j)

end Selection
