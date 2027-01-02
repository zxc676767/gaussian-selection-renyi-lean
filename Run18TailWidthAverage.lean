import Run18TailWidthUniform

/-! Mean error per original label for varying alphabets. This
permits exponential growth strictly below the overlap threshold. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

variable {a ε : ℝ}

theorem tailwidth18_average {c : ℝ} (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hl : Tendsto (fun i => b i*log ((N i+1:ℕ) : ℝ)) F (𝓝 c))
    (hc : c < horizon18Z/6)
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i)) :
    Tendsto (fun i => (tailwidth18Z (P i) (b i) (f i) -
      tailtay18C * shiftpair18Cost (tailwidth18Y (P i) (J i) (b i))) / ((N i:ℝ)+1))
        F (𝓝 0) := by
  obtain ⟨a,ha,ht⟩ := exists_between
    (show c / horizon18Z < 1/6 from
      (div_lt_iff₀ centerlaw18_z).mpr (by linarith only [hc]))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hv,star18_growth (N:=fun i => N i+1) hb hl ha,
    tailwidth18_uniform hp hb hm ht he] with i hi hn hh
  have h : 0 < (N i:ℝ)+1 := by positivity
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos h,div_lt_iff₀ h]
  exact hh _ _ _ hn hi.1 hi.2.1 hi.2.2

end Selection
