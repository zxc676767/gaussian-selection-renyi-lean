import Run18TailTieWindow
import Run18TailTieBracket

/-! A genuine tie as close as desired to its limiting transition, inside a disjoint interval. -/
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

def tailtie18Witness (n d : ℕ) (ε u h : ℝ) :=
  h ∈ Ioo (0:ℝ) (log 2) ∧ centerlaw18M u h ∈ tailtie18Window d ∧
  |centerlaw18M u h - rung18Next d| < ε ∧ tailbr18Tie n d (d+1) (1+u) h

theorem tailtie18_witness (hd : 0 < d) (hn : d < n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∃ h, tailtie18Witness n d ε u h := by
  have ho : IsOpen (tailtie18Window d) := isOpen_Ioo
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (tailtie18_inside hd))
  filter_upwards [tailtie18_close hd hn (lt_min he hδ)] with u hu
  obtain ⟨h,hh,hm,ht⟩ := hu
  have hb := lt_min_iff.mp hm
  refine ⟨h,hh,hB ?_,hb.1,ht⟩
  rw [Metric.mem_ball,Real.dist_eq]
  exact hb.2

theorem tailtie18_witnesses (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ j : Fin (n-1), ∃ h, tailtie18Witness n (j.val+1) ε u h := by
  apply eventually_all.mpr
  exact fun j => tailtie18_witness (Nat.succ_pos _) (by omega) he

end Selection
