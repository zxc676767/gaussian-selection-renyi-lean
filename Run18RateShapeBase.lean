import Run18RateMassResult
import Run18RateDilScale

/-! The scale uses the true total of the followers so that the transformed coordinates have the prescribed mass exactly. -/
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

def rateshape18G (p : Fin (n+1) → ℝ) (j : Fin (n+1)) (u h : ℝ) :=
  ratemass18S p j u / centerlaw18M u h * ratedil18D u

def rateshape18V (p : Fin (n+1) → ℝ) (j : Fin (n+1)) (u h : ℝ) (k : Fin n) :=
  tailwidth18Y p j u k / rateshape18G p j u h

theorem rateshape18_m (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    Tendsto (fun i => ratedil18M (b i) (f i)) F (𝓝 m) := by
  simpa only [ratedil18M,div_one] using hm.div (ratedil18_d hb) one_ne_zero

theorem rateshape18_g (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i)) :
    Tendsto (fun i => rateshape18G (P i) (J i) (b i) (f i)) F (𝓝 1) := by
  have ht := ((tailmass18_limit hp hb hm hv).div hm hp.ne').mul (ratedil18_d hb)
  rw [div_self hp.ne',one_mul] at ht
  exact ht

theorem rateshape18_shift (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i)) :
    Tendsto (fun i => (rateshape18G (P i) (J i) (b i) (f i)-1) /
      ratescale18R (b i)) F (𝓝 ratedil18K) := by
  have ht := (((ratemass18_result hp hb hm hv).div hm hp.ne').mul (ratedil18_d hb)).add
    (ratedil18_shift hb)
  rw [zero_div,zero_mul,zero_add] at ht
  apply ht.congr'
  filter_upwards [hm.eventually (lt_mem_nhds hp),ratescale18_pos hb] with i hi hr
  simp only [Pi.div_apply,rateshape18G]
  have h : 0 < centerlaw18M (b i) (f i) := hi
  field_simp
  ring

end Selection
