import Sharp10IntTune
import Sharp10Error

/-! Outward rounding through each operation at the two ends of a cell. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


def sharp10Fi (a : Cert8Box) :=
  let A := sharp10Ai a
  let B := sharp10Bi a
  let C := sharp10Ci a
  cert8BoxMul (cert8BoxSub (cert8BoxMul A C) (cert8BoxMul sharp10Gi (cert8BoxPow B 2)))
    (cert8BoxSub (cert8BoxConst 1)
      (cert8BoxMul (cert8BoxMul (cert8BoxPow a 2) (cert8BoxRat 1 2)) sharp10Ki)) +
    cert8BoxMul a (cert8BoxMul sharp10Ki (cert8BoxMul A B))

def sharp10Mi (a : Cert8Box) :=
  let A := sharp10Ai a
  let B := sharp10Bi a
  let C := sharp10Ci a
  cert8BoxMul (cert8BoxConst 4) A + B + cert8BoxPow B 2 + cert8BoxMul A C +
    cert8BoxMul (cert8BoxMul (cert8BoxConst 2) B) C + cert8BoxRat 1 (10^40)

def sharp10Threshold (a b : Cert8Box) :=
  cert8BoxMul (cert8BoxMul (sharp10Mi b) (cert8BoxPow (cert8BoxSub b a) 2))
    (cert8BoxRat 1 8) + cert8BoxRat 1 (10^15)

theorem sharp10_half {a : Cert8Box} (ha : Cert8In a x) :
    Cert8In (cert8BoxMul a (cert8BoxRat 1 2)) (x/2) := by
  have hh : Cert8In (cert8BoxRat 1 2) (1/2) := by
    simpa only [Int.cast_one,Int.cast_ofNat] using cert8_box_rat 1 2 (by norm_num)
  rw [show x/2=x*(1/2) by ring]
  exact ha.mul hh

theorem sharp10_eighth {a : Cert8Box} (ha : Cert8In a x) :
    Cert8In (cert8BoxMul a (cert8BoxRat 1 8)) (x/8) := by
  have hh : Cert8In (cert8BoxRat 1 8) (1/8) := by
    simpa only [Int.cast_one,Int.cast_ofNat] using cert8_box_rat 1 8 (by norm_num)
  rw [show x/8=x*(1/8) by ring]
  exact ha.mul hh

theorem sharp10_Fi {a : Cert8Box} (ha : Cert8In a x) : Cert8In (sharp10Fi a) (sharp10Fq x) := by
  obtain ⟨hA,hB,hC⟩ := sharp10_integer ha
  have h1 := (hA.mul hC).sub (sharp10_gi.mul (hB.pow 2))
  have h2 := sharp10_one.sub ((sharp10_half (ha.pow 2)).mul sharp10_Ki)
  exact (h1.mul h2).add (ha.mul (sharp10_Ki.mul (hA.mul hB)))

theorem sharp10_Mi {a : Cert8Box} (ha : Cert8In a x) : Cert8In (sharp10Mi a) (sharp10Mq x) := by
  obtain ⟨hA,hB,hC⟩ := sharp10_integer ha
  have h := (((sharp10_four.mul hA).add hB).add (hB.pow 2)).add (hA.mul hC)
  exact (h.add ((sharp10_two.mul hB).mul hC)).add (sharp10_eps 40)

theorem sharp10_threshold {a b : Cert8Box} (ha : Cert8In a x) (hb : Cert8In b y) :
    Cert8In (sharp10Threshold a b) (sharp10Mq y*(y-x)^2/8 + 1/10^15) :=
  (sharp10_eighth ((sharp10_Mi hb).mul ((hb.sub ha).pow 2))).add (sharp10_eps 15)

def Sharp10Check (a b : Cert8Box) : Prop :=
  (cert8BoxConst (-3)).2 ≤ a.1 ∧ a.2 ≤ b.1 ∧ b.2 ≤ (cert8BoxConst 3).1 ∧
  (sharp10Threshold a b).2 ≤ (sharp10Fi a).1 ∧ (sharp10Threshold a b).2 ≤ (sharp10Fi b).1

theorem sharp10_order {a b : Cert8Box} (ha : Cert8In a x) (hb : Cert8In b y)
    (h : a.2 ≤ b.1) : x ≤ y :=
  le_of_mul_le_mul_right (ha.2.trans ((Int.cast_le.mpr h).trans hb.1)) cert8_denpos

theorem sharp10_check {a b : Cert8Box} (ha : Cert8In a x) (hb : Cert8In b y)
    (h : Sharp10Check a b) : Sharp10Edge x y := by
  obtain ⟨hl,hm,hr,h1,h2⟩ := h
  have hn : Cert8In (cert8BoxConst (-3)) (-3) := by
    simpa only [Int.cast_neg,Int.cast_ofNat] using cert8_box_const (-3)
  have ht := sharp10_threshold ha hb
  exact ⟨sharp10_order hn ha hl,sharp10_order ha hb hm,sharp10_order hb sharp10_three hr,
    sharp10_order ht (sharp10_Fi ha) h1,sharp10_order ht (sharp10_Fi hb) h2⟩

end Selection
