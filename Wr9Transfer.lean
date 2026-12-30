import Wr9Bounds
import Cross9Step
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

theorem wr9_atBot (u : List ℤ) : Tendsto (fun x => wr9 (millsV x) u) atBot (𝓝 (wr9 0 u)) :=
  ((wr9_cont u).continuousAt.tendsto).comp millsV_left_limit

theorem wr9_transfer_2 {x y : ℝ} (hxy : x < y) (hx : 0 ≤ wr9F2 x)
    (hg : ∀ u v, u < v → v ≤ y → 0 ≤ wr9F3 u → 0 < wr9F3 v) :
    0 < wr9F2 y := by
  have hl : Tendsto wr9F2 atBot (𝓝 0) := by
    have hh := (((wr9_atBot wr9P20).mul ((millsL_left_limit.pow 2).pow 0)).add
      ((wr9_atBot wr9P21).mul ((millsL_left_limit.pow 2).pow 1)))
    simp only [pow_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_pow (by decide : (1:ℕ) ≠ 0),
      zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,add_zero,mul_one,show wr9 0 wr9P20 = 0 by
        rw [wr9P20,wr9,zero_mul,add_zero,Int.cast_zero]] at hh
    unfold wr9F2
    simpa only [pow_zero,mul_one] using hh
  have he : ∀ᶠ z in atBot, wr9b2 z < 0 := by
    have hb := (wr9_atBot wr9Q20).add ((wr9_atBot wr9Q21).mul (millsL_left_limit.pow 2))
    refine hb.eventually (gt_mem_nhds ?_)
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,wr9Q20,wr9_first]
    norm_num
  have hc (x : ℝ) : 0 < wr9c2 x := by
    have hv := millsV_pos x
    have hu := sub_pos.mpr (millsV_lt_one x)
    have h0 : wr9c2 x = 8*(millsV x)^6*(1-millsV x)^3 := by
      norm_num [wr9c2,wr9C2,wr9]
      ring
    rw [h0]
    positivity
  have hA : Continuous wr9a2 := (wr9_piece_cont _).mul wr9_lcont
  have hB : Continuous wr9b2 :=
    (wr9_piece_cont _).add ((wr9_piece_cont _).mul (wr9_lcont.pow 2))
  have ha (z : ℝ) : 0 ≤ wr9a2 z := by
    rw [wr9a2,wr9_square_2]
    exact mul_nonneg (sq_nonneg _) (millsL_pos z).le
  exact cross9_step (fun x => (wr9_has_2 x).differentiableAt)
    hl hA hB he ha hc (wr9_bnonzero) wr9_eq_2 hxy hx hg

theorem wr9_transfer_1 {x y : ℝ} (hxy : x < y) (hx : 0 ≤ wr9F1 x)
    (hg : ∀ u v, u < v → v ≤ y → 0 ≤ wr9F2 u → 0 < wr9F2 v) :
    0 < wr9F1 y := by
  have hl : Tendsto wr9F1 atBot (𝓝 0) := by
    have hh := ((((wr9_atBot wr9P10).mul ((millsL_left_limit.pow 2).pow 0)).add
      ((wr9_atBot wr9P11).mul ((millsL_left_limit.pow 2).pow 1))).add
      ((wr9_atBot wr9P12).mul ((millsL_left_limit.pow 2).pow 2)))
    simp only [pow_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_pow (by decide : (1:ℕ) ≠ 0),
      zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,add_zero,mul_one,show wr9 0 wr9P10 = 0 by
        rw [wr9P10,wr9,zero_mul,add_zero,Int.cast_zero]] at hh
    unfold wr9F1
    simpa only [pow_zero,mul_one] using hh
  have he : ∀ᶠ z in atBot, wr9b1 z < 0 := by
    have hb := (wr9_atBot wr9Q10).add ((wr9_atBot wr9Q11).mul (millsL_left_limit.pow 2))
    refine hb.eventually (gt_mem_nhds ?_)
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,wr9Q10,wr9_first]
    norm_num
  have hc (x : ℝ) : 0 < wr9c1 x := by
    have hv := millsV_pos x
    have hu := sub_pos.mpr (millsV_lt_one x)
    have h0 : wr9c1 x = 36*(millsV x)^3 := by
      norm_num [wr9c1,wr9C1,wr9]
      ring
    rw [h0]
    positivity
  have hA : Continuous wr9a1 := (wr9_piece_cont _).mul wr9_lcont
  have hB : Continuous wr9b1 :=
    (wr9_piece_cont _).add ((wr9_piece_cont _).mul (wr9_lcont.pow 2))
  have ha (z : ℝ) : 0 ≤ wr9a1 z := by
    rw [wr9a1,wr9_square_1]
    exact mul_nonneg (sq_nonneg _) (millsL_pos z).le
  exact cross9_step (fun x => (wr9_has_1 x).differentiableAt)
    hl hA hB he ha hc (wr9_qnonzero) wr9_eq_1 hxy hx hg

theorem wr9_transfer_0 {x y : ℝ} (hxy : x < y) (hx : 0 ≤ wr9F0 x)
    (hg : ∀ u v, u < v → v ≤ y → 0 ≤ wr9F1 u → 0 < wr9F1 v) :
    0 < wr9F0 y := by
  have hl : Tendsto wr9F0 atBot (𝓝 0) := by
    have hh := (((((wr9_atBot wr9P00).mul ((millsL_left_limit.pow 2).pow 0)).add
      ((wr9_atBot wr9P01).mul ((millsL_left_limit.pow 2).pow 1))).add
      ((wr9_atBot wr9P02).mul ((millsL_left_limit.pow 2).pow 2))).add
      ((wr9_atBot wr9P03).mul ((millsL_left_limit.pow 2).pow 3)))
    simp only [pow_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_pow (by decide : (1:ℕ) ≠ 0),
      zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,add_zero,mul_one,show wr9 0 wr9P00 = 0 by
        rw [wr9P00,wr9,zero_mul,add_zero,Int.cast_zero]] at hh
    unfold wr9F0
    simpa only [pow_zero,mul_one] using hh
  have he : ∀ᶠ z in atBot, wr9b0 z < 0 := by
    have hb := (wr9_atBot wr9Q00).add ((wr9_atBot wr9Q01).mul (millsL_left_limit.pow 2))
    refine hb.eventually (gt_mem_nhds ?_)
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,wr9Q00,wr9_first]
    norm_num
  have hc (x : ℝ) : 0 < wr9c0 x := by
    have hv := millsV_pos x
    have hu := sub_pos.mpr (millsV_lt_one x)
    have h0 : wr9c0 x = 2*(1-millsV x)^2 := by
      norm_num [wr9c0,wr9C0,wr9]
      ring
    rw [h0]
    positivity
  have hA : Continuous wr9a0 := (wr9_piece_cont _).mul wr9_lcont
  have hB : Continuous wr9b0 :=
    (wr9_piece_cont _).add ((wr9_piece_cont _).mul (wr9_lcont.pow 2))
  have ha (z : ℝ) : 0 ≤ wr9a0 z := by
    rw [wr9a0,wr9_square_0]
    exact mul_nonneg (sq_nonneg _) (millsL_pos z).le
  exact cross9_step (fun x => (wr9_has_0 x).differentiableAt)
    hl hA hB he ha hc (fun x _ => wr9_cubic_lead x) wr9_eq_0 hxy hx hg

end Selection
