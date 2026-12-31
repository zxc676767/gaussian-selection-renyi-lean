import Slide11Table

noncomputable section
namespace Selection
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048

def slide11Term (a : Cert8Box) (i : ℕ) (j : Fin 64) : Step11Data :=
  let w := slide11W i j
  let x := cert8BoxSub (s11cert8T i j) a
  let r := s11cert8BoxOmega x
  (cert8BoxMul w r,cert8BoxMul w (cert8BoxMul r (s11cert8BoxL x)),
    cert8BoxMul w (cert8BoxMul r (s11cert8BoxQ x)))

def slide11Strip (a : Cert8Box) (i : ℕ) : ℕ → Step11Data
  | 0 => 0
  | n+1 => slide11Strip a i n + slide11Term a i ⟨n%64,Nat.mod_lt _ (by decide)⟩

def slide11Tail (d : ℕ → Step11Data) (k : ℕ) : ℕ → Step11Data
  | 0 => 0
  | n+1 => slide11Tail d k n + d (k+n)

def slide11At (a : ℤ) := cert8BoxRat a 10000000
def slide11Size (a : ℕ) := cert8BoxRat a 10000000
def slide11Slack (x : Cert8Box) : Cert8Box := x + ((-(10^50),10^50) : Cert8Box)

def slide11CutL (a : Option ℕ) (b : Cert8Box) : Cert8Box := match a with
  | none => 0
  | some k => s11cert8BoxL (cert8BoxSub (cert8BoxRat (zoneTick k) 3000) b)

def slide11CutQ (a : Option ℕ) (b : Cert8Box) : Cert8Box := match a with
  | none => 0
  | some k => s11cert8BoxQ (cert8BoxSub (cert8BoxRat (zoneTick k) 3000) b)

def slide11Test (d : ℕ → Step11Data) (y ρ : ℤ) (a : Option ℕ) (v : ℕ) :=
  let k := a.getD 0
  let t := slide11Tail d k (55-k)
  let F := slide11Slack t.1
  let M := slide11Slack t.2.1
  let Q := slide11Slack t.2.2
  let u := slide11CutL a (slide11At y)
  let q := slide11CutQ a (slide11At y)
  let m := slide11Size v
  let D := cert8BoxSub M (cert8BoxMul u F)
  let R := cert8BoxSub Q (cert8BoxMul q F)
  let target := cert8BoxMul m (cert8BoxMul (cert8BoxRat 769801 1000000) m + slide11At ρ)
  let b := cert8BoxMul R (cert8BoxSub m u) + cert8BoxMul D (cert8BoxSub q target)
  decide (0 < b.1)

def slide11Chain (d : ℕ → Step11Data) (y ρ : ℤ) (m : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (100000000000000000000 < (m : ℤ) * (230199 * m - 1000000 * ρ))
  | (k,b)::xs => decide (k < 55 ∧ m ≤ b) &&
      slide11Test d y ρ (some k) m && slide11Test d y ρ (some k) b &&
      slide11Chain d y ρ b xs

def slide11OK (d : ℕ → Step11Data) (x y ρ : ℤ) (m : ℕ) (l : List (ℕ × ℕ)) :=
  decide (-30000000 ≤ x ∧ x < y ∧ y ≤ 30000000 ∧
    -182 * 10000000 * 10000000 * x ≤ ρ * (2000 * 10000000^2 - 91*x^2) ∧ 0 < m) &&
    slide11Test d y ρ none m && slide11Chain d y ρ m l

end Selection
