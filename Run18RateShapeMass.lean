import Run18RateShapeBase

/-! The new tail has exact mass M/D. The identity also holds with zero followers among the coordinates. -/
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

theorem rateshape18_mass (hl : Law p) (hs : 0 < ratemass18S p j u)
    (hm : 0 < centerlaw18M u h) (hd : 0 < ratedil18D u) :
    rateshape18V p j u h ∈ shiftpair18Set n (ratedil18M u h) := by
  have ha : tailwidth18Y p j u ∈ shiftpair18Set n (ratemass18S p j u) :=
    tailmass18_delete hl j (centerlaw18_radius u)
  have hg : 0 < rateshape18G p j u h := mul_pos (div_pos hs hm) hd
  refine ⟨fun k => div_nonneg (ha.1 k) hg.le,?_⟩
  simp only [rateshape18V,← Finset.sum_div,ha.2,rateshape18G,ratedil18M]
  field_simp
  ring

theorem rateshape18_set (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i)) :
    ∀ᶠ i in F, rateshape18V (P i) (J i) (b i) (f i) ∈
      shiftpair18Set n (ratedil18M (b i) (f i)) := by
  have hs : Tendsto (fun i => ratemass18S (P i) (J i) (b i)) F (𝓝 m) :=
    tailmass18_limit hp hb hm hv
  filter_upwards [hv,hs.eventually (lt_mem_nhds hp),hm.eventually (lt_mem_nhds hp),
    (ratedil18_d hb).eventually (lt_mem_nhds zero_lt_one)] with i hi hq hM hd
  exact rateshape18_mass hi.1 hq hM hd

end Selection
