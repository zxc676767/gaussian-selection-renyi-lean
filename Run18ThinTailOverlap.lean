import Run18ThinTailFlat
import Run18ThinOverlapResult
import Run18TailCorrectResult

/-! The overlap correction for minimizers decays faster than every inverse power of the center, with a constraint on positive followers alone. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem thintail18_overlap (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (ha : a < 1/2) (q : ℕ) (he : 0 < ε) :
    ∀ᶠ i in F, ∀ (n : ℕ) (p : Fin (n+1) → ℝ) (j : Fin (n+1)),
      ((star18Set p j).card : ℝ) ≤ exp (a*centerlaw18K (b i)) →
      Orbit11Opt false (1+b i) (f i) p → (∀ k, p k ≤ p j) →
      |(centerlaw18K (b i))^q * ((√(centerlaw18K (b i)))^3 *
        ((star18Cost p j - gaussianWidth p) / centerlaw18R (b i)))| < ε := by
  have hx := (centerlaw18_escape hb).eventually
    (thinoverlap18_result ha (show 1 ≤ m+1 by linarith) (q+2) he)
  have ht := (tailcorr18_sqrt hb).abs
  rw [abs_zero] at ht
  filter_upwards [hx,ht.eventually (gt_mem_nhds zero_lt_one),centerlaw18_domain hp hb hm,
    star18_window hp hb hm,(centerlaw18_escape hb).eventually (eventually_gt_atTop 0)]
    with i hi hs hh hw hk
  intro n p j hn ho hj
  obtain ⟨hd,hf⟩ := thintail18_flat hh.1 hh.2.1 ho hj
  have hl := hi _ p j ho.1 (tailmass18_pos ho.1 hj) hd hn (fun k h =>
    (hf k h).trans_le (div_le_div_of_nonneg_right (hw _ p j ho.1 ho.2.1 hj) (by positivity)))
  rw [←tailcorr18_convert hk,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hs.le).trans_lt hl

end Selection
