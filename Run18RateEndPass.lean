import Run18RateEndSmall
import Run18RateCostResult

/-! Transfer the weighted derivative estimate to the whole nonnegative axis along each converging path, with no lower bound on positive coordinates. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem rateend18_above (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto g F (𝓝 m)) (hp : ∀ᶠ i in F, (b i)^2 ≤ g i) :
    Tendsto (fun i => ratecost18E (b i) (g i)) F (𝓝 0) := by
  have hm : ∀ᶠ i in F, g i < m+1 := hg.eventually (gt_mem_nhds (by linarith))
  have h1 := ratecost18_result (g:=fun _ => m+1) hb (rateend18_square hb)
    tendsto_const_nhds ((hp.and hm).mono fun _ h => ⟨le_rfl,h.1.trans_lt h.2⟩)
  have h2 := ratecost18_result (g:=fun _ => m+1) hb hg tendsto_const_nhds (hp.and hm)
  have h3 := rateend18_small (g:=fun i => (b i)^2) hb
    (Eventually.of_forall fun _ => ⟨sq_nonneg _,le_rfl⟩)
  have h := (h1.sub h2).add h3
  rw [sub_zero,add_zero] at h
  apply h.congr'
  filter_upwards with i
  ring

theorem rateend18_pass (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto g F (𝓝 m)) (hp : ∀ᶠ i in F, 0 ≤ g i) :
    Tendsto (fun i => ratecost18E (b i) (g i)) F (𝓝 0) := by
  have h1 := rateend18_above hb (hg.max (rateend18_square hb))
    (Eventually.of_forall fun _ => le_max_right _ _)
  have h2 := rateend18_small (g:=fun i => min (g i) ((b i)^2)) hb
    (hp.mono fun _ h => ⟨le_min h (sq_nonneg _),min_le_right _ _⟩)
  have h3 := rateend18_small (g:=fun i => (b i)^2) hb
    (Eventually.of_forall fun _ => ⟨sq_nonneg _,le_rfl⟩)
  have h := (h1.add h2).sub h3
  rw [add_zero,sub_zero] at h
  apply h.congr'
  filter_upwards with i
  change ratecost18E (b i) (max (g i) ((b i)^2)) + ratecost18E (b i) (min (g i) ((b i)^2)) -
    ratecost18E (b i) ((b i)^2) = _
  rcases le_total (g i) ((b i)^2) with hl|hl
  · rw [max_eq_right hl,min_eq_left hl,add_sub_cancel_left]
  rw [max_eq_left hl,min_eq_right hl,add_sub_cancel_right]

end Selection
