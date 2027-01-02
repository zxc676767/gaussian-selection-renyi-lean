import Run18RateCompareBounds
import Run18RateConeResult

/-! A negligible barrier from two paths is simultaneously a lower or upper bound for the normalized logarithmic shift whenever the corresponding weak comparisons hold. -/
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

theorem ratecompare18_result (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i))
    (hw : ∀ᶠ i in F, Law (Q i) ∧ entropy (1+b i) (Q i) = f i ∧
      ∀ k, Q i k ≤ Q i (L i))
    (hd : v ∈ shiftpair18Set n m) (hg : w ∈ shiftpair18Set n m)
    (hy : 0 < y) (he : ∀ k, w k = y) (hn : v ≠ w)
    (hV : Tendsto (fun i => ratecone18T (P i) (J i) (b i) m) F (𝓝 v))
    (hW : Tendsto (fun i => ratecone18T (Q i) (L i) (b i) m) F (𝓝 w)) :
    ∃ d : ι → ℝ, Tendsto d F (𝓝 0) ∧ ∀ᶠ i in F,
      (gaussianWidth (Q i) ≤ gaussianWidth (P i) →
        shiftpair18Cost (ratecone18T (P i) (J i) (b i) m) ≤
          shiftpair18Cost (ratecone18T (Q i) (L i) (b i) m) →
        d i ≤ ratecone18L (b i) (f i) m / ratescale18R (b i)) ∧
      (gaussianWidth (P i) ≤ gaussianWidth (Q i) →
        shiftpair18Cost (ratecone18T (Q i) (L i) (b i) m) ≤
          shiftpair18Cost (ratecone18T (P i) (J i) (b i) m) →
        ratecone18L (b i) (f i) m / ratescale18R (b i) ≤ d i) := by
  have hz := (ratecone18_result hp hb hm hw).sub (ratecone18_result hp hb hm hv)
  simp only [sub_zero,← sub_div] at hz
  obtain ⟨ha,ht⟩ := rateslope18_result hd hg hy he hn hV hW hz
  refine ⟨fun i => ratecompare18B (P i) (Q i) (J i) (L i) (b i) (f i) m,ht,?_⟩
  filter_upwards [hm.eventually (lt_mem_nhds hp),ratescale18_pos hb,ha] with i hM hr hi
  exact ratecompare18_bounds hp hM hr hi

end Selection
