import Run18TailRegionStable
import Run18TailRegionUniform

/-! Apply the integer formula to the actual parameter M, simultaneously for all entropies in a compact region. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {a : ℝ} {d l : ℕ} {q : Fin (n+1) → ℝ} {S : Finset (Fin n)}

theorem tailreg18_path [NeZero n] (hp : 0 < m) (hx : tailflat18Off n m)
    (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    ∀ᶠ i in F, tailflat18Class n (1+b i) (f i)
      (rung18Index n (centerlaw18M (b i) (f i))) := by
  filter_upwards [tailflat18_exact hp hx hb hm,tailreg18_stable hp hx hm] with i hi he
  rw [he]
  exact hi

theorem tailreg18_local [NeZero n] {K : Set ℝ} (hK : IsCompact K)
    (hk : ∀ m ∈ K, 0 < m ∧ tailflat18Off n m) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, centerlaw18M u h ∈ K →
      tailflat18Class n (1+u) h (rung18Index n (centerlaw18M u h)) := by
  apply tailreg18_uniform hK centerlaw18M
  intro G f m hm hG hg
  exact tailreg18_path (hk m hm).1 (hk m hm).2
    (show Tendsto (fun u : ℝ => u) G (𝓝[>] 0) from tendsto_id.mono_left hG) hg

end Selection
