import Run18TailTieWitness
import Run18TailTieCount

/-! For all sufficiently small orders choose all n-1 distinct ties in increasing entropy, with exact labelled counts. -/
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

theorem tailtie18_result (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ u ∈ Ioo 0 δ, ∃ H : Fin (n-1) → ℝ, StrictMono H ∧
      ∀ j : Fin (n-1), tailtie18Witness n (j.val+1) ε u (H j) ∧
        {p : Fin (n+1) → ℝ | Orbit11Opt false (1+u) (H j) p}.ncard =
          (n+1)*(n+1).choose (j.val+1+1) := by
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  obtain ⟨δ,hd,ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((tailtie18_witnesses n he).and (centerlaw18_d_pos hb))
  refine ⟨δ,hd,?_⟩
  intro u hu
  obtain ⟨hw,hp⟩ := ht hu
  have hm := centerlaw18_mono hu.1 hp
  choose H hH using hw
  refine ⟨H,?_,fun j => ⟨hH j,tailtie18_count (Nat.succ_pos _)
    (lt_add_of_pos_right _ hu.1) (hH j).2.2.2⟩⟩
  intro i j hij
  exact hm.lt_iff_lt.mp (tailtie18_order (Nat.succ_lt_succ hij) (hH i).2.1 (hH j).2.1)

end Selection
