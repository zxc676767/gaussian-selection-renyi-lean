import Run18TinyEventLimit
import Run18TinyEventTie
import Run18TinyCutResult

/-! Every fixed adjacent transition survives in every admissible growing dimension and has the same entropy, both orbits and an exact count. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tinyevent18_result (ha : a < 1/6) (r : ℕ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, rateuniversal18H r u ∈ Ioo 0 (log 2) ∧
      ∀ n : ℕ, r+2 ≤ n → ((n+1:ℕ):ℝ) ≤ exp (a*centerlaw18K u) →
      tinyevent18Exact n r u (rateuniversal18H r u) ∧
      ∀ h : ℝ, rateuniversal18Tie n r u h ↔ h = rateuniversal18H r u := by
  have hp : 0 < rung18Next (r+1) := rung18_positive (Nat.succ_pos _) (Nat.succ_pos _)
  have hx : rung18Next (r+1) < rung18Next (r+2) := rung18_step (Nat.succ_pos _) (by omega)
  have hc := tinycut18_result (K:=Icc (rung18Next (r+1)) (rung18Next (r+2))) isCompact_Icc
    (fun _ hm => hp.trans_le hm.1) ha (r+1) (fun _ hm => hm.2)
  filter_upwards [hc,tinycut18_right r,(tinyevent18_limit r).eventually (gt_mem_nhds hx),
    rateuniversal18_unique r] with u ht hr hs he
  have hy : rung18Next (r+1) ≤ centerlaw18M u (rateuniversal18H r u) :=
    le_of_not_gt fun h => (lt_irrefl _) (hr _ h.le)
  obtain ⟨hh,hb⟩ := ht _ ⟨hy,hs.le⟩
  refine ⟨hh,?_⟩
  intro n hn hw
  have hl := (hb n (by omega) hw).1
  rw [min_eq_right hn] at hl
  have ho := tinyevent18_tie hl
  refine ⟨ho,fun h => ⟨fun hz => (he _).mp ⟨n,hz⟩,?_⟩⟩
  rintro rfl
  refine ⟨hh.1,?_,?_⟩ <;> rw [ho.1]
  · exact Or.inl rfl
  · exact Or.inr rfl

end Selection
