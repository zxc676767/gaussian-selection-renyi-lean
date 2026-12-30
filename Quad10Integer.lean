import Quad10Core
import Quad10Rule
import Cert8BoxPhi
import Cert8Moments

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem quad10_z {a : ℝ} {A : Cert8Box} (h : Cert8In A a) (i : ℕ) :
    Cert8In (quad10BZ A i) (quad10Z a i) := by
  have h1 : Cert8In (cert8BoxConst 12) 12 := by simpa using cert8_box_const 12
  convert h.add ((h1.sub h).mul (cert8_box_rat i 16 (by decide))) using 1
  unfold quad10Z
  push_cast
  ring

theorem quad10_bhw : Cert8In (cert8BoxRat 1 2) (1/2) := by
  simpa using cert8_box_rat 1 2 (by decide)

theorem quad10_bw {a : ℝ} {A : Cert8Box} (h : Cert8In A a) (i : ℕ) (j : Fin 64) :
    Cert8In (quad10BW A i j) (quad10W a i j) := by
  convert (((quad10_z h (i+1)).sub (quad10_z h i)).mul quad10_bhw).mul (cert8_W j) using 1
  unfold quad10W
  ring

theorem quad10_bx {a : ℝ} {A : Cert8Box} (h : Cert8In A a) (i : ℕ) (j : Fin 64) :
    Cert8In (quad10BX A i j) (quad10X a i j) := by
  convert ((((quad10_z h (i+1)).sub (quad10_z h i)).mul quad10_bhw).mul (cert8_X j)).add
    (((quad10_z h (i+1)).add (quad10_z h i)).mul quad10_bhw) using 1
  unfold quad10X
  ring

theorem quad10_group (x a : Cert8Box) (G : Cert8Box → Cert8Box) (i n : ℕ) :
    quad10Group x a G i n =
      ∑ j ∈ Finset.range n, quad10Term x a G i ⟨j%64,by omega⟩ := by
  induction n with
  | zero => simp [quad10Group]
  | succ n ih => rw [quad10Group,ih,Finset.sum_range_succ]

theorem quad10_total (x a : Cert8Box) (G : Cert8Box → Cert8Box) (n : ℕ) :
    quad10Total x a G n = ∑ i ∈ Finset.range n, ∑ j : Fin 64, quad10Term x a G i j := by
  induction n with
  | zero => simp [quad10Total]
  | succ n ih =>
    rw [quad10Total,ih,Finset.sum_range_succ,quad10_group]
    congr 1

theorem quad10_in {x a : ℝ} {X A : Cert8Box} (hx : Cert8In X x) (ha : Cert8In A a)
    {f : ℝ → ℝ} {G : Cert8Box → Cert8Box}
    (hf : ∀ {t : ℝ} {T : Cert8Box}, Cert8In T t → Cert8In (G T) (f t)) :
    Cert8In (quad10Total X A G 16) (quad10Sum x a f) := by
  rw [quad10Sum,zoneQRule,quad10_total]
  apply cert8_box_sum
  intro i _
  apply cert8_box_sum
  intro j _
  have ht := quad10_bx ha i j
  exact (quad10_bw ha i j).mul ((ht.omega.mul (ht.sub hx).phi).mul (hf ht))

end Selection
