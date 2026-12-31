import Cert8Line
import Cert8Chunk

/-! Sharing panel sums does not alter the comparisons. This identity
also exposes a smaller job for independent kernel replay. -/
noncomputable section
open Finset
namespace Selection

abbrev Cert8Column := ℕ → Cert8Box × Cert8Box × Cert8Box

def cert8UseF (v : Cert8Column) (k : ℕ) := ∑ i ∈ range (55-k), (v (k+i)).1
def cert8UseM (v : Cert8Column) (k : ℕ) := ∑ i ∈ range (55-k), (v (k+i)).2.1
def cert8UseQ (v : Cert8Column) (k : ℕ) := ∑ i ∈ range (55-k), (v (k+i)).2.2

def cert8Restore (v : Cert8Column) (r : Option ℕ × ℕ) (Y : Cert8Box) : Cert8Box :=
  let k := r.1.getD 0
  let u := cert8CutL r.1 Y
  let q := cert8CutQ r.1 Y
  let F := cert8UseF v k
  let d := cert8BoxSub (cert8UseM v k) (cert8BoxMul u F)
  let z := cert8BoxSub (cert8UseQ v k) (cert8BoxMul q F)
  cert8BoxScalar Y d z u q (cert8UseF v r.2) (cert8UseM v r.2)

def cert8Reuse (v : Cert8Column) (i : Fin 31) (j : Fin 384) :=
  cert8Within (cert8Restore v (cert8CodeAt i) (cert8AngleBox j.val)) (cert8Target i j.val)

theorem cert8_restore {v : Cert8Column} {j : ℕ}
    (h : ∀ k < 55, cert8Triple k j = v k) (r : Option ℕ × ℕ) :
    cert8Line (cert8Weights cert8CutWitness cert8PointWitness) r (cert8AngleBox j) =
      cert8Restore v r (cert8AngleBox j) := by
  let w := cert8Weights cert8CutWitness cert8PointWitness
  let a := cert8AngleBox j
  have hF (k : ℕ) : cert8BoxF w k a = cert8UseF v k := by
    unfold cert8BoxF cert8BoxSum cert8UseF
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    exact congrArg Prod.fst (h (k+i) (by omega))
  have hM (k : ℕ) : cert8BoxM w k a = cert8UseM v k := by
    unfold cert8BoxM cert8BoxSum cert8UseM
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    exact congrArg (fun t => t.2.1) (h (k+i) (by omega))
  have hQ (k : ℕ) : cert8BoxR w k a = cert8UseQ v k := by
    unfold cert8BoxR cert8BoxSum cert8UseQ
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    exact congrArg (fun t => t.2.2) (h (k+i) (by omega))
  change cert8Line w r a = cert8Restore v r a
  simp only [cert8Line,cert8Restore,hF,hM,hQ]

theorem cert8_reuse {v : Cert8Column} (i : Fin 31) (j : Fin 384)
    (h : ∀ k < 55, cert8Triple k j.val = v k)
    (hc : cert8Reuse v i j = true) :
    cert8LineTest (cert8Weights cert8CutWitness cert8PointWitness) i j = true := by
  rw [cert8LineTest,cert8_restore h]
  exact hc

end Selection
