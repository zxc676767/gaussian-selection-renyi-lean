import Sharp10Grid
import Sharp10IntMargin

/-! A finite integer-only sufficient condition for the global threshold.
The 94+90+90 cell comparisons remain separate proof obligations. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


open SharpGap

def sharp10Ri (i : ℕ) := cert8BoxMul (cert8BoxRat 3 10000) (cert8BoxPow (cert8BoxRat 11 10) i)
def sharp10Li (i : ℕ) := cert8BoxMul (cert8BoxRat (-3) 10000) (cert8BoxPow (cert8BoxRat 27 25) i)
def sharp10Ti (i : ℕ) := cert8BoxSub (cert8BoxRat (-3) 10)
  (cert8BoxMul (cert8BoxRat 41 1800) (cert8BoxConst i))

theorem sharp10_Ri (i : ℕ) : Cert8In (sharp10Ri i) (sharp10Right i) := by
  have h1 : Cert8In (cert8BoxRat 3 10000) 0.0003 := by
    convert cert8_box_rat 3 10000 (by norm_num) using 1
    norm_num
  have h2 : Cert8In (cert8BoxRat 11 10) (11/10) := by
    simpa only [Int.cast_ofNat] using cert8_box_rat 11 10 (by norm_num)
  exact h1.mul (h2.pow i)

theorem sharp10_Li (i : ℕ) : Cert8In (sharp10Li i) (sharp10Left i) := by
  have h1 : Cert8In (cert8BoxRat (-3) 10000) (-0.0003) := by
    convert cert8_box_rat (-3) 10000 (by norm_num) using 1
    norm_num
  have h2 : Cert8In (cert8BoxRat 27 25) (27/25) := by
    simpa only [Int.cast_ofNat] using cert8_box_rat 27 25 (by norm_num)
  rw [sharp10Left,← neg_mul]
  exact h1.mul (h2.pow i)

theorem sharp10_Ti (i : ℕ) : Cert8In (sharp10Ti i) (sharp10Far i) := by
  have h1 : Cert8In (cert8BoxRat (-3) 10) (-0.3) := by
    convert cert8_box_rat (-3) 10 (by norm_num) using 1
    norm_num
  have h2 : Cert8In (cert8BoxRat 41 1800) (41/1800) := by
    simpa only [Int.cast_ofNat] using cert8_box_rat 41 1800 (by norm_num)
  have h3 : Cert8In (cert8BoxConst i) i := by
    simpa only [Int.cast_natCast] using cert8_box_const i
  rw [sharp10Far,show 41*(i:ℝ)/1800=41/1800*i by ring]
  exact h1.sub (h2.mul h3)

def Sharp10Arithmetic : Prop :=
  (∀ i : Fin 94, Sharp10Check (sharp10Ri i) (sharp10Ri (i.val+1))) ∧
  (∀ i : Fin 90, Sharp10Check (sharp10Li (i.val+1)) (sharp10Li i)) ∧
  (∀ i : Fin 90, Sharp10Check (sharp10Ti (i.val+1)) (sharp10Ti i))

theorem sharp10_arithmetic_grid (hc : Sharp10Arithmetic) : Sharp10Grid :=
  ⟨fun i => sharp10_check (sharp10_Ri _) (sharp10_Ri _) (hc.1 i),
    fun i => sharp10_check (sharp10_Li _) (sharp10_Li _) (hc.2.1 i),
    fun i => sharp10_check (sharp10_Ti _) (sharp10_Ti _) (hc.2.2 i)⟩

theorem sharp10_arithmetic_center (hc : Sharp10Arithmetic) : Sharp9Center :=
  sharp10_grid_center (sharp10_arithmetic_grid hc)

theorem sharp10_arithmetic_rank (hc : Sharp10Arithmetic) : RankThree triadOrder :=
  sharp10_grid_rank (sharp10_arithmetic_grid hc)

theorem sharp10_arithmetic_iff (hc : Sharp10Arithmetic) (ha : 1 < α) :
    RankThree α ↔ triadOrder ≤ α :=
  sharp10_grid_iff (sharp10_arithmetic_grid hc) ha

variable {h : ℝ} [NeZero n]

theorem sharp10_arithmetic_min_P (ha0 : triadOrder ≤ α) (hc : Sharp10Arithmetic)
    (hg : n ≤ 3 ∨ RankGrid) (hh : h ∈ Icc 0 (log n)) :
    ∃ P : Fin n → ℝ, Law P ∧ entropy α P = h ∧ Antitone P ∧
      (positiveSupport P).card = ⌈exp h⌉₊ ∧
      (TwoPattern P ⌈exp h⌉₊ 0 ∨ TwoPattern P (⌈exp h⌉₊-1) 1) ∧
      IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} P ∧
      ∀ q : Fin n → ℝ,
        (Law q ∧ entropy α q = h ∧ IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q) ↔
          ∃ σ : Equiv.Perm (Fin n), q = P ∘ σ :=
  sharp9_center_min_P ha0 (sharp10_arithmetic_center hc) hg hh

theorem sharp10_arithmetic_max_Q (ha0 : triadOrder ≤ α) (hc : Sharp10Arithmetic) (hg : n ≤ 3 ∨ RankGrid)
    (hh : 0 < h) (hu : h < log n) :
    ∃ Q ∈ fullList n α h, TwoPattern Q 1 (n-1) ∧
      ∀ p : Fin n → ℝ,
        (Law p ∧ entropy α p = h ∧ IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} p) ↔
          ∃ σ : Equiv.Perm (Fin n), p = Q ∘ σ :=
  sharp9_center_max_Q ha0 (sharp10_arithmetic_center hc) hg hh hu

end Selection
