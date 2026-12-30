import Sharp10Integer

/-! A recursion on natural numbers for direct kernel evaluation of the three
integer moment sums, with a bridge to the analytic enclosures. -/
noncomputable section
open Finset
namespace Selection

abbrev Sharp10Data := Cert8Box × Cert8Box × Cert8Box

def sharp10Term (a : Cert8Box) (i : ℕ) (j : Fin 64) : Sharp10Data :=
  let w := sharp10Weights i j
  let x := cert8BoxSub (cert8T i j) a
  let r := cert8BoxOmega x
  (cert8BoxMul w r,cert8BoxMul w (cert8BoxMul r (cert8BoxL x)),
    cert8BoxMul w (cert8BoxMul r (cert8BoxQ x)))

def sharp10Strip (a : Cert8Box) (i : ℕ) : ℕ → Sharp10Data
  | 0 => 0
  | n+1 => sharp10Strip a i n + sharp10Term a i ⟨n%64,Nat.mod_lt _ (by decide)⟩

def sharp10Panels (a : Cert8Box) : ℕ → Sharp10Data
  | 0 => 0
  | n+1 => sharp10Panels a n + sharp10Strip a n 64

theorem sharp10_strip_range (a : Cert8Box) (i n : ℕ) :
    sharp10Strip a i n = ∑ j ∈ range n, sharp10Term a i ⟨j%64,Nat.mod_lt _ (by decide)⟩ := by
  induction n with
  | zero => simp [sharp10Strip]
  | succ n ih => rw [sharp10Strip,ih,sum_range_succ]

theorem sharp10_strip_sum (a : Cert8Box) (i : ℕ) :
    sharp10Strip a i 64 = ∑ j : Fin 64, sharp10Term a i j := by
  rw [sharp10_strip_range,Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (sharp10Term a i) (Fin.ext (Nat.mod_eq_of_lt j.isLt))

theorem sharp10_panels_range (a : Cert8Box) (n : ℕ) :
    sharp10Panels a n = ∑ i ∈ range n, ∑ j : Fin 64, sharp10Term a i j := by
  induction n with
  | zero => simp [sharp10Panels]
  | succ n ih => rw [sharp10Panels,ih,sharp10_strip_sum,sum_range_succ]

theorem sharp10_panels_eq (a : Cert8Box) :
    sharp10Panels a 55 = (sharp10Ai a,sharp10Bi a,sharp10Ci a) := by
  rw [sharp10_panels_range]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [Prod.fst_sum,Prod.snd_sum,sharp10Term,sharp10Ai,sharp10Bi,sharp10Ci,
      cert8BoxF,cert8BoxM,cert8BoxR,cert8BoxSum,Nat.zero_add,Nat.sub_zero]

theorem sharp10_project {x y z : Cert8Box} {r : Sharp10Data} (h : (x,y,z) = r) :
    x = r.1 ∧ y = r.2.1 ∧ z = r.2.2 := by
  subst r
  exact ⟨rfl,rfl,rfl⟩

theorem sharp10_panel_values {a : Cert8Box} {r : Sharp10Data} (h : sharp10Panels a 55 = r) :
    sharp10Ai a = r.1 ∧ sharp10Bi a = r.2.1 ∧ sharp10Ci a = r.2.2 := by
  exact sharp10_project ((sharp10_panels_eq a).symm.trans h)

abbrev Sharp10Block := Cert8Box × Cert8Box × Cert8Box × Cert8Box
abbrev Sharp10Results := Sharp10Data × Sharp10Data × Sharp10Data × Sharp10Data

def sharp10Row (u : Sharp10Block) (i : ℕ) : Sharp10Results :=
  (sharp10Strip u.1 i 64,sharp10Strip u.2.1 i 64,
    sharp10Strip u.2.2.1 i 64,sharp10Strip u.2.2.2 i 64)

def sharp10BlockSum (u : Sharp10Block) : ℕ → Sharp10Results
  | 0 => 0
  | n+1 => sharp10BlockSum u n + sharp10Row u n

theorem sharp10_block_zero (u : Sharp10Block) : sharp10BlockSum u 0 = 0 := rfl

theorem sharp10_block_step {u : Sharp10Block} {i : ℕ} {r s : Sharp10Results}
    (hr : sharp10BlockSum u i = r) (hs : sharp10Row u i = s) :
    sharp10BlockSum u (i+1) = r+s := by
  rw [sharp10BlockSum,hr,hs]

theorem sharp10_block_eq (u : Sharp10Block) (n : ℕ) :
    sharp10BlockSum u n = (sharp10Panels u.1 n,sharp10Panels u.2.1 n,
      sharp10Panels u.2.2.1 n,sharp10Panels u.2.2.2 n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sharp10BlockSum,ih]; rfl

theorem sharp10_four_project {x y z w : Sharp10Data} {r : Sharp10Results} (h : (x,y,z,w) = r) :
    x = r.1 ∧ y = r.2.1 ∧ z = r.2.2.1 ∧ w = r.2.2.2 := by
  subst r
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem sharp10_block_parts {u : Sharp10Block} {r : Sharp10Results}
    (h : sharp10BlockSum u 55 = r) :
    sharp10Panels u.1 55 = r.1 ∧ sharp10Panels u.2.1 55 = r.2.1 ∧
    sharp10Panels u.2.2.1 55 = r.2.2.1 ∧ sharp10Panels u.2.2.2 55 = r.2.2.2 :=
  sharp10_four_project ((sharp10_block_eq u 55).symm.trans h)

def sharp10StoredSum (d : ℕ → Sharp10Results) : ℕ → Sharp10Results
  | 0 => 0
  | i+1 => sharp10StoredSum d i + d i

theorem sharp10_stored {u : Sharp10Block} {d : ℕ → Sharp10Results} {n : ℕ}
    (h : ∀ i < n, sharp10Row u i = d i) : sharp10BlockSum u n = sharp10StoredSum d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sharp10StoredSum]
    exact sharp10_block_step (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

end Selection
