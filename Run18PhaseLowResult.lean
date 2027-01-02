import Run18PhaseLowScores
import Run18PhaseLowSmall
import Run18RootDirectFunction

/-! On an explicit interval near zero the Gaussian residual is at least three times the angular correction, uniformly over every low-entropy arc. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M β H : ℝ}

def phaselow18Gap (k l m : ℕ) (α h u : ℝ) :=
  let d := orbit11Radius k l m α h u
  orbit11A k l m u d ^ (α-1) - orbit11C k l m u d ^ (α-1)

theorem phaselow18_result (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hh : h ≤ log ↑(k+l : ℕ))
    (hu : u ∈ Ioo 0 (phaselow18Cut α (k+l+m))) :
    0 < phaselow18Gap k l m α h u ∧
    3*u * phaselow18Gap k l m α h u < rootdirect18F k l m α h u := by
  have hs : u < 1/8 := (lt_min_iff.mp hu.2).1
  have ht : u < 1 := by linarith only [hs]
  have S : Orbit11Shape k l m u := ⟨hk,hm,hu.1,ht⟩
  let d := orbit11Radius k l m α h u
  have hd : Orbit11Scale k l m α h u d := S.scale ha lo hi
  obtain ⟨hc,hcb,hba⟩ := S.ordered hd.1
  rw [rootdirect18_eq ha hk hm lo hi ⟨hu.1,ht⟩]
  have he : 4*u * (orbit11A k l m u d ^ (α-1) - orbit11C k l m u d ^ (α-1)) <
      orbit11A k l m u d ^ (α-1) - orbit11B k l m u d ^ (α-1) := by
    rcases le_total (phaselow18D (α-1)) d with hy|hy
    · exact phaselow18_large (sub_pos.mpr ha) (hc.trans hcb) hba hc hu.1 hs hy
        (phaselow18_scores S hl hd.1)
    rw [Nat.cast_add] at hh
    exact phaselow18_small ha (Nat.cast_pos.mpr hk) (Nat.cast_nonneg l)
      (show (1:ℝ) ≤ m by exact_mod_cast hm) hc hcb hba (S.total d) hd.2 hh hu.2
        (phaselow18_floor S hd.1 hy)
  refine ⟨sub_pos.mpr (Real.rpow_lt_rpow hc.le (hcb.trans hba) (sub_pos.mpr ha)),?_⟩
  unfold phaselow18Gap orbit11Residual
  dsimp only [d] at he ⊢
  linarith only [he]

end Selection
