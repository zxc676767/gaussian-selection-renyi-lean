import Run18PhaseLowResult
import Orbit11PathOrder

/-! Monotonicity of the three ordered probabilities along the entropy arc supplies a one-sided affine lower bound for the residual. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M β H : ℝ}
variable {F G : ℝ → ℝ} {w : ℝ}

theorem phaseslope18_path (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m))
    (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo u 1) :
    rootdirect18F k l m α h u - (v-u)*phaselow18Gap k l m α h u ≤
      rootdirect18F k l m α h v := by
  have S : Orbit11Shape k l m u := ⟨hk,hm,hu.1,hu.2⟩
  have T : Orbit11Shape k l m v := ⟨hk,hm,hu.1.trans hv.1,hv.2⟩
  have hd := S.scale ha lo hi
  have he := T.scale ha lo hi
  obtain ⟨hx,hy,hz⟩ := orbit11_path ha hl S T hd he hv.1
  have hβ := sub_pos.mpr ha
  obtain ⟨hp,hp',_⟩ := S.ordered hd.1
  obtain ⟨hq,hq',_⟩ := T.ordered he.1
  have hA := Real.rpow_lt_rpow ((hp.trans hp').trans (S.ordered hd.1).2.2).le hx hβ
  have hB := Real.rpow_lt_rpow (hq.trans hq').le hy hβ
  have hC := Real.rpow_lt_rpow hp.le hz hβ
  rw [rootdirect18_eq ha hk hm lo hi hu,rootdirect18_eq ha hk hm lo hi ⟨T.middle,hv.2⟩]
  dsimp only [orbit11Residual,phaselow18Gap]
  linarith only [mul_lt_mul_of_pos_left hA (sub_pos.mpr hv.2),hB,
    mul_lt_mul_of_pos_left hC T.middle]

end Selection
