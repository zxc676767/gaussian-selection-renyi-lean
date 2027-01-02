import Run18TailWidthIdentity
import Run18TailMassSums

/-! The total normalized mass outside an arbitrary label has a positive lower bound independent of dimension. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tinywidth18_deficit (hp : Law p) (hu : 0 < u) (he : entropy (1+u) p = h)
    (j : Fin (n+1)) : 1-exp (-(u*h)) ≤ (1+u)*(1-p j) := by
  have hn : 0 ≤ ∑ i ∈ Finset.univ.erase j, p i ^ (1+u) :=
    Finset.sum_nonneg fun i _ => rpow_nonneg (hp.1 i) _
  linarith only [hn,tailmass18_sum hp hu he j,tailmass18_top (hp.1 j) hu]

theorem tinywidth18_floor (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    ∀ᶠ i in F, ∀ (n : ℕ) (p : Fin (n+1) → ℝ) (j : Fin (n+1)),
      Law p → entropy (1+b i) p = f i →
      m*centerlaw18L/2 < ∑ k, tailwidth18Y p j (b i) k := by
  obtain ⟨h0,h1⟩ := tendsto_nhdsWithin_iff.mp hb
  have ht := (hm.mul (centerlaw18_d hb)).div (h0.const_add 1) (by norm_num)
  rw [add_zero,div_one] at ht
  filter_upwards [h1,centerlaw18_d_pos hb,
    ht.eventually (lt_mem_nhds (half_lt_self (mul_pos hp centerlaw18_pos)))] with i hu hd hi
  intro n p j hl he
  have hr := centerlaw18_radius (b i)
  have hb' : 0 < b i := hu
  unfold tailwidth18Y
  rw [(tailmass18_delete hl j hr).2]
  refine lt_of_lt_of_le hi ?_
  rw [Pi.div_apply,div_le_iff₀ (by positivity : 0 < 1 + b i),centerlaw18M,
    div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ (mul_pos hd hr) hr]
  have hc := tinywidth18_deficit hl hb' he j
  convert mul_le_mul_of_nonneg_right hc (mul_pos hd hr).le using 1 <;> ring

end Selection
