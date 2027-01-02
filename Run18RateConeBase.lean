import Run18RateShapeResult

/-! Rescale the followers onto a fixed simplex of total mass m. This normalization is invariant under a common change in their size. -/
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

def ratecone18T (p : Fin (n+1) → ℝ) (j : Fin (n+1)) (u m : ℝ) (k : Fin n) :=
  tailwidth18Y p j u k / ratemass18S p j u * m

def ratecone18L (u h m : ℝ) := log (ratedil18M u h) - log m

def ratecone18Z (p : Fin (n+1) → ℝ) (u h m : ℝ) :=
  tailwidth18Z p u h * m / (tailtay18C * centerlaw18M u h)

def ratecone18E (p : Fin (n+1) → ℝ) (j : Fin (n+1)) (u h m : ℝ) :=
  ratecone18Z p u h m - (shiftpair18Cost (ratecone18T p j u m) -
    2 * ratecone18L u h m * ratewidth18P (ratecone18T p j u m) + (ratecone18L u h m)^2*m)

theorem ratecone18_set (hp : 0 < m) (hl : Law p) (hs : 0 < ratemass18S p j u) :
    ratecone18T p j u m ∈ shiftpair18Set n m := by
  have ha : tailwidth18Y p j u ∈ shiftpair18Set n (ratemass18S p j u) :=
    tailmass18_delete hl j (centerlaw18_radius u)
  refine ⟨fun k => mul_nonneg (div_nonneg (ha.1 k) hs.le) hp.le,?_⟩
  simp only [ratecone18T,← Finset.sum_mul,← Finset.sum_div,ha.2,div_self hs.ne',one_mul]

theorem ratecone18_map (hp : 0 < m) (hs : 0 < ratemass18S p j u)
    (hd : 0 < ratedil18D u) :
    (fun k => ratecone18T p j u m k / (m/ratedil18M u h)) = rateshape18V p j u h := by
  funext k
  rw [ratecone18T,rateshape18V,ratedil18M,rateshape18G]
  field_simp
  ring

end Selection
