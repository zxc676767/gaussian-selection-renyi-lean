import Cut18Bound
import Curve10RefRank

/-! A dimension cutoff uniform in width and in every order above a fixed one. -/
noncomputable section
open Real Set
namespace Selection

def cut18Dim (a : ℝ) : ℕ := 1 + rankN (rankR (a-1))

variable {n k d : ℕ} [NeZero n] {α a w : ℝ}

theorem cut18_dim_pos (a : ℝ) : 0 < cut18Dim a := by
  unfold cut18Dim
  omega

theorem cut18_dim_le (ha : 1 < a) (hh : a ≤ α) : cut18Dim α ≤ cut18Dim a := by
  apply Nat.add_le_add_left
  apply curve10_ref_rank_mono
  exact div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.mpr (sub_pos.mpr ha))
    (sqrt_le_sqrt (sub_le_sub_right hh 1))

theorem cut18_big {p : Fin n → ℝ} (hk : 0 < k) (hn : k ≤ n)
    (hw : w ≤ orbit11UniformWidth k) (ha : 1 < a) (hh : a ≤ α)
    (hp : Orbit12Winner false α w p) (hj : k < (positiveSupport p).card) :
    (positiveSupport p).card ≤ cut18Dim a := by
  have hα := ha.trans_le hh
  obtain ⟨hw',ho⟩ := (orbit12_dual hα).mp hp
  have he : ¬smallEnd p := fun h => hj.not_le (orbit12_small_cap hk hn hp.1 h (hw'.trans_le hw))
  exact (rank_min_law hα hp.1 rfl ho.2.2 he).1.trans (cut18_dim_le ha hh)

/-- A high cut must occur below the dimension cutoff and is fully
realized in that smaller dimension. This includes equality of orders. -/
theorem cut18_reduce [NeZero d] (hk : 0 < k) (hn : k ≤ n) (hd : d ≤ n)
    (hw : w ∈ Icc 0 (orbit11UniformWidth k)) (ha : 1 < a)
    (hr : cut18Dim a ≤ d) (hc : a ≤ orbit12Cut n k w) :
    k < d ∧ orbit12Cut n k w = orbit12Cut d k w := by
  have ht := ha.trans_le hc
  obtain ⟨p,hp,hj⟩ := (orbit12_cut_big hk hn hw ht).mpr le_rfl
  change k < (positiveSupport p).card at hj
  have hb := (cut18_big hk hn hw.2 ha hc hp hj).trans hr
  have hkd := hj.trans_le hb
  obtain ⟨q,hq,he⟩ := orbit12_restrict ht hd hp hb
  refine ⟨hkd,le_antisymm ?_ ?_⟩
  · exact (orbit12_cut_big hk hkd.le hw ht).mp ⟨q,hq,hj.trans_eq he.symm⟩
  rw [orbit12_update hk hkd.le hd hw]
  exact le_max_left _ _

theorem cut18_tail (hk : 0 < k) (hn : k ≤ n)
    (hw : w ∈ Icc 0 (orbit11UniformWidth k)) (ha : 1 < a)
    (hr : cut18Dim a ≤ k) : orbit12Cut n k w < a := by
  letI : NeZero k := ⟨hk.ne'⟩
  exact lt_of_not_ge (fun h => (lt_irrefl k) (cut18_reduce hk hn hn hw ha hr h).1)

/-- Until the smaller dimension is exact its error is strictly less
than the prescribed increment, uniformly over all widths. -/
theorem cut18_approx [NeZero d] (hk : 0 < k) (hkd : k ≤ d) (hd : d ≤ n)
    (hw : w ∈ Icc 0 (orbit11UniformWidth k))
    (ha : 1 < a) (hr : cut18Dim a ≤ d) :
    0 ≤ orbit12Cut n k w - orbit12Cut d k w ∧
      orbit12Cut n k w - orbit12Cut d k w < a-1 := by
  constructor
  · rw [orbit12_update hk hkd hd hw]
    exact sub_nonneg.mpr (le_max_left _ _)
  rcases lt_or_ge (orbit12Cut n k w) a with h|h
  · linarith only [h,(orbit12_cut_bounds hk hkd hw.2).1]
  rw [(cut18_reduce hk (hkd.trans hd) hd hw ha hr h).2,sub_self]
  exact sub_pos.mpr ha

end Selection
