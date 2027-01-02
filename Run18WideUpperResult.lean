import Run18WideUpperBase

/-! The binary competitor gives the same limiting upper bound for all minimizers with no restriction on dimension. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem wideupper18_limit (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) (s : ℝ) :
    Tendsto (fun i => wideupper18U (b i) (f i) s) F (𝓝 (2*m)) := by
  have ht := (tendsto_nhdsWithin_iff.mp hb).1
  have hs := (centerlaw18_deficit hb hm).div (ht.const_add 1) (by norm_num)
  rw [add_zero,div_one] at hs
  have hq := (tailcorr18_price hb).mul hs
  have he : 2/centerlaw18L * (m*centerlaw18L) = 2*m := by
    have hp := centerlaw18_pos
    field_simp
    ring
  rw [he] at hq
  have hv := (tendsto_inv_atTop_zero.comp (centerlaw18_escape hb)).pow 2
  have hw := hq.add (hv.const_mul s)
  rw [show (0:ℝ)^2=0 by norm_num,mul_zero,add_zero] at hw
  simpa only [wideupper18U,Function.comp_apply,Pi.div_apply,inv_pow,
    div_eq_mul_inv,tailcharge18B] using hw

theorem wideupper18_result (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    ∃ g : ι → ℝ, Tendsto g F (𝓝 (2*m)) ∧
      ∀ᶠ i in F, ∀ (n : ℕ) (p : Fin (n+1) → ℝ),
      Orbit11Opt false (1+b i) (f i) p →
      gaussianWidth p / centerlaw18R (b i) / √(centerlaw18K (b i)) ≤ g i := by
  let s := tailtay18C*(m*(rung18P m 1+1))
  refine ⟨_,wideupper18_limit hb hm (s+1),?_⟩
  filter_upwards [centerlaw18_domain hp hb hm,
    (centerlaw18_escape hb).eventually (eventually_gt_atTop 0),
    (trcross18_value 1 hp hb hm).eventually (gt_mem_nhds (lt_add_of_pos_right s zero_lt_one))]
    with i hh hk hv
  intro n p ho
  have hu : 0 < b i := by linarith only [hh.1]
  exact wideupper18_bound hk ((tinymin18_bound hu hh.2.1 ho).trans hv.le)

end Selection
