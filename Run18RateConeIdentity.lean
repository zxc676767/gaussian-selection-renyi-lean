import Run18RateConeBase

/-! The exact dilation identity on the fixed simplex accounts for the quadratic term without requiring a rate of convergence of the mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}

theorem ratecone18_sum (hd : 0 < x) (hv : v ∈ shiftpair18Set n m) :
    x * shiftpair18Cost (fun k => v k / x) = shiftpair18Cost v +
      2 * log x * ratewidth18P v + (log x)^2 * m := by
  rw [shiftpair18Cost,Finset.mul_sum]
  simp only [ratedil18_identity hd,Finset.sum_add_distrib,← Finset.mul_sum,
    shiftpair18Cost,ratewidth18P,hv.2]

theorem ratecone18_identity (hp : 0 < m) (hl : Law p) (hs : 0 < ratemass18S p j u)
    (hm : 0 < centerlaw18M u h) (hd : 0 < ratedil18D u) :
    ratecone18E p j u h m =
      (tailwidth18Z p u h - tailtay18C * ratedil18D u * shiftpair18Cost
        (rateshape18V p j u h)) * m / (tailtay18C * centerlaw18M u h) := by
  have hw : 0 < ratedil18M u h := div_pos hm hd
  have ht := ratecone18_sum (div_pos hp hw) (ratecone18_set hp hl hs)
  rw [ratecone18_map hp hs hd,log_div hp.ne' hw.ne',
    show log m - log (ratedil18M u h) = -ratecone18L u h m by
      rw [ratecone18L,neg_sub],neg_sq,mul_neg,neg_mul,← sub_eq_add_neg] at ht
  rw [ratecone18E,← ht,ratecone18Z,ratedil18M]
  have hc := tailunif18_pos
  field_simp
  ring

end Selection
