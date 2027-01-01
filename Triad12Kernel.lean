import Quad10Core

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

abbrev Triad12Data := Cert8Box × Cert8Box × Cert8Box

def triad12One (_ : Cert8Box) : Cert8Box := cert8BoxConst 1

def triad12Term (x : ℤ) (i : ℕ) (j : Fin 64) : Triad12Data :=
  let a := arc10Unit (-12000)
  let w := quad10BW a i j
  let t := quad10BX a i j
  let f := cert8BoxMul (cert8BoxOmega t) (cert8BoxPhi (cert8BoxSub t (arc10Unit x)))
  (cert8BoxMul w (cert8BoxMul f (triad12One t)),
    cert8BoxMul w (cert8BoxMul f (cert8BoxL t)),cert8BoxMul w (cert8BoxMul f (cert8BoxQ t)))

def triad12Group (x : ℤ) (i : ℕ) : ℕ → Triad12Data
  | 0 => 0
  | n+1 => triad12Group x i n + triad12Term x i ⟨n%64,Nat.mod_lt _ (by decide)⟩

def triad12Sum (x : ℤ) : ℕ → Triad12Data
  | 0 => 0
  | n+1 => triad12Sum x n + triad12Group x n 64

def Triad12Check (A : Triad12Data) (l r : ℤ) : Prop :=
  let p := A.1.2 + 10^82
  let m := A.2.1.1 - 10^82
  let q := A.2.2.2 + 10^82
  0 < l ∧ 0 < r ∧ 0 < 26*l-67500 ∧ 0 < m ∧ 0 < q ∧
  p*r ≤ 10^4*m ∧ A.2.1.2+10^82 ≤ 5*(A.1.1-10^82) ∧
  25*l*q*p ≤ (26*l-67500)*m^2

instance (A : Triad12Data) (l r : ℤ) : Decidable (Triad12Check A l r) := by
  unfold Triad12Check
  infer_instance

def Triad12Node (x l r : ℤ) : Prop := 0 ≤ x ∧ Triad12Check (triad12Sum x 16) l r

theorem triad12_zero (x : ℤ) : triad12Sum x 0 = 0 := rfl

theorem triad12_step {x : ℤ} {n : ℕ} {a b : Triad12Data}
    (ha : triad12Sum x n = a) (hb : triad12Group x n 64 = b) :
    triad12Sum x (n+1) = a+b := by rw [triad12Sum,ha,hb]

theorem triad12_node {x l r : ℤ} {a : Triad12Data} (ha : triad12Sum x 16 = a)
    (h : 0 ≤ x ∧ Triad12Check a l r) : Triad12Node x l r :=
  ⟨h.1,ha.symm ▸ h.2⟩

end Selection
