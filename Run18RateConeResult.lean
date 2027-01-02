import Run18RateConeIdentity

/-! The remainder is negligible for arbitrary feasible paths with a prescribed positive limiting mass, even under changes of support. -/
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

theorem ratecone18_result (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i)) :
    Tendsto (fun i => ratecone18E (P i) (J i) (b i) (f i) m / ratescale18R (b i))
      F (𝓝 0) := by
  have hs : Tendsto (fun i => ratemass18S (P i) (J i) (b i)) F (𝓝 m) :=
    tailmass18_limit hp hb hm hv
  have ht := ((rateshape18_result hp hb hm hv).mul_const m).div
    (hm.const_mul tailtay18C) (mul_pos tailunif18_pos hp).ne'
  rw [zero_mul,zero_div] at ht
  apply ht.congr'
  filter_upwards [hv,hs.eventually (lt_mem_nhds hp),hm.eventually (lt_mem_nhds hp),
    (ratedil18_d hb).eventually (lt_mem_nhds zero_lt_one)] with i hi hx hM hd
  simp only [Pi.div_apply,ratecone18_identity hp hi.1 hx hM hd]
  ring

end Selection
