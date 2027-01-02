import Run18ThinTailResult
import Run18TinyWidthResult

/-! For minimizers below the enlarged support threshold, some follower is uniformly visible on the normalized scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem thinbound18_atom (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (ha : a < 1/2) (s : ℝ) :
    ∃ δ > (0:ℝ), ∀ᶠ i in F, ∀ (n : ℕ) (p : Fin (n+1) → ℝ) (j : Fin (n+1)),
      ((star18Set p j).card : ℝ) ≤ exp (a*centerlaw18K (b i)) → Orbit11Opt false (1+b i) (f i) p →
      (∀ k, p k ≤ p j) → tailwidth18Z p (b i) (f i) ≤ s →
      ∃ k, δ < tailwidth18Y p j (b i) k := by
  let L := m*centerlaw18L/2
  have hL : 0 < L := half_pos (mul_pos hp centerlaw18_pos)
  let A := (|s|+1)/L
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨δ,hδ,hc⟩ := tinycost18_result hb A
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hc,tinywidth18_floor hp hb hm,thintail18_result hp hb hm ha 0 zero_lt_one]
    with i hi hf hd
  intro n p j hn ho hj hz
  by_contra! hh
  have hw := hd n p j hn ho hj
  rw [pow_zero,one_mul,abs_lt] at hw
  have hr := (tailmass18_delete ho.1 j (centerlaw18_radius (b i))).1
  have hx : |s|+1 < ∑ k, tailcost18U (b i) (tailwidth18Y p j (b i) k) := by
    calc
      _ = A*L := (div_mul_cancel₀ _ hL.ne').symm
      _ < A * ∑ k, tailwidth18Y p j (b i) k :=
        mul_lt_mul_of_pos_left (hf _ p j ho.1 ho.2.1) hA
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => hi _ ⟨hr k,hh k⟩
  linarith only [hw.1,hz,hx,le_abs_self s]

end Selection
