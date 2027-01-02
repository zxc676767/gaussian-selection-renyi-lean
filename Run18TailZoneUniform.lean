import Run18TailZoneBand
import Run18TailZoneDecision

/-! A single small-order bound gives the finite decision on every positive compact set, with no excluded transition points. -/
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

theorem tailzone18_uniform [NeZero n] {ε : ℝ} (he : 0 < ε) {K : Set ℝ}
    (hK : IsCompact K) (hk : ∀ m ∈ K, 0 < m) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, centerlaw18M u h ∈ K →
      1 < 1+u ∧ tailzone18Valid n (1+u) h (tailzone18Rows n ε u h) := by
  have hv : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, centerlaw18M u h ∈ K →
      1 < 1+u ∧ h ∈ Ioo 0 (log 2) ∧
      ((¬ ∃ d, tailzone18Near n d ε (centerlaw18M u h)) →
        tailflat18Class n (1+u) h (rung18Index n (centerlaw18M u h))) := by
    apply tailreg18_uniform hK centerlaw18M
    intro G f m hm hG hg
    have hb : Tendsto (fun u : ℝ => u) G (𝓝[>] 0) := tendsto_id.mono_left hG
    filter_upwards [centerlaw18_domain (hk m hm) hb hg,
      tailzone18_safe (n:=n) he (hk m hm) hb hg] with u hu hs
    exact ⟨hu.1,hu.2.1,hs⟩
  filter_upwards [hv,tailzone18_all n] with u hu hf
  intro h hh
  obtain ⟨ha,h0,hl⟩ := hu h hh
  refine ⟨ha,tailzone18_decide (hk _ hh) hl ?_⟩
  intro d hd
  exact tailzone18_choose hd.1 hd.2.1 ha h0 (hf d hd.1 hd.2.1 h hd.2.2.1)

end Selection
