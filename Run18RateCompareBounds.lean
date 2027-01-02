import Run18RateCompareOrder
import Run18RateSlopeResult

/-! Weak inequalities suffice for either side of the displacement estimate when finite widths and limiting costs have opposite order. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {q : Fin (n+1) → ℝ} {k : Fin (n+1)}

def ratecompare18B (p q : Fin (n+1) → ℝ) (j k : Fin (n+1)) (u h m : ℝ) :=
  ((ratecone18E q k u h m - ratecone18E p j u h m) / ratescale18R u) /
    rateslope18A (ratecone18T p j u m) (ratecone18T q k u m)

theorem ratecompare18_bounds (hp : 0 < m) (hm : 0 < centerlaw18M u h)
    (hr : 0 < ratescale18R u)
    (ha : 0 < rateslope18A (ratecone18T p j u m) (ratecone18T q k u m)) :
    (gaussianWidth q ≤ gaussianWidth p →
      shiftpair18Cost (ratecone18T p j u m) ≤ shiftpair18Cost (ratecone18T q k u m) →
      ratecompare18B p q j k u h m ≤ ratecone18L u h m / ratescale18R u) ∧
    (gaussianWidth p ≤ gaussianWidth q →
      shiftpair18Cost (ratecone18T q k u m) ≤ shiftpair18Cost (ratecone18T p j u m) →
      ratecone18L u h m / ratescale18R u ≤ ratecompare18B p q j k u h m) := by
  constructor
  · intro hw hc
    rw [ratecompare18B,div_le_iff₀ ha,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hr,
      rateslope18A,ratecone18E,ratecone18E]
    linarith only [ratecompare18_order hp hm hw,hc]
  intro hw hc
  rw [ratecompare18B,le_div_iff₀ ha,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hr,
    rateslope18A,ratecone18E,ratecone18E]
  linarith only [ratecompare18_order hp hm hw,hc]

end Selection
