import Slide11Kernel

noncomputable section
namespace Selection

def quarter11Test (d : ℕ → Step11Data) (y ρ : ℤ) (a : Option ℕ) (v : ℕ) :=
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
  let target := cert8BoxMul m (cert8BoxMul (cert8BoxRat 750000 1000000) m + slide11At ρ)
  let b := cert8BoxMul R (cert8BoxSub m u) + cert8BoxMul D (cert8BoxSub q target)
  decide (0 < b.1)

def quarter11Chain (d : ℕ → Step11Data) (y ρ : ℤ) (m : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (100000000000000000000 < (m : ℤ) * (250000 * m - 1000000 * ρ))
  | (k,b)::xs => decide (k < 55 ∧ m ≤ b) &&
      quarter11Test d y ρ (some k) m && quarter11Test d y ρ (some k) b &&
      quarter11Chain d y ρ b xs

def quarter11OK (d : ℕ → Step11Data) (x y ρ : ℤ) (m : ℕ) (l : List (ℕ × ℕ)) :=
  decide (-30000000 ≤ x ∧ x < y ∧ y ≤ 30000000 ∧
    -166 * 10000000 * 10000000 * x ≤ ρ * (2000 * 10000000^2 - 83*x^2) ∧ 0 < m) &&
    quarter11Test d y ρ none m && quarter11Chain d y ρ m l

end Selection
