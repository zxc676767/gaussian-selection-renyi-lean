import Orbit12Price
import Orbit12Anchor
import RepeatMinimum

/-! On the fixed domain up to w_k, every winner with more than k
labels is bounded away from all lower faces, locally uniformly in
the order. In particular this side of a tie is closed as well. -/
noncomputable section
open Real Set
namespace Selection

variable {n k : ℕ} [NeZero n] {p : Fin n → ℝ} {α γ w : ℝ}

theorem orbit12_small_cap (hk : 0 < k) (hn : k ≤ n)
    (hp : Law p) (hs : smallEnd p) (hw : gaussianWidth p ≤ orbit11UniformWidth k) :
    (positiveSupport p).card ≤ k := by
  have ha : (1:ℝ) < 2 := by norm_num
  have hb : (24:ℝ)/17 ≤ 2 := by norm_num
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hh : log k ∈ Icc 0 (log n) :=
    ⟨log_nonneg (by exact_mod_cast hk),log_le_log hk' (by exact_mod_cast hn)⟩
  obtain ⟨r,hr,he,_,hc,_,hm,_⟩ := gaussian_strong_P hb hh
  rw [exp_log hk',Nat.ceil_natCast] at hc
  have ho : Orbit11Opt false 2 (log k) r := ⟨hr,he,hm⟩
  have hm' := (gaussian_strong_min_iff hb hp rfl).mpr hs
  have ho' : Orbit11Opt false 2 (entropy 2 p) p := ⟨hp,rfl,hm'⟩
  have hh' : entropy 2 p ∈ Icc 0 (log n) := ⟨entropy_nonneg hp ha,entropy_le_log hp ha⟩
  have hle : entropy 2 p ≤ log k := by
    by_contra! h
    have ht := orbit12_order n false ha hh hh' h
    rw [ho.width12 ha,ho'.width12 ha,orbit12_uniform_value ha hk hr he hc] at ht
    exact ht.not_le hw
  rw [smallEnd_support ha hp rfl hs]
  exact Nat.ceil_le.mpr ((le_log_iff_exp_le hk').mp hle)

theorem orbit12_strong_cap (hk : 0 < k) (hn : k ≤ n)
    (ha : 24/17 ≤ α) (hw : w ≤ orbit11UniformWidth k)
    (hp : Orbit12Winner false α w p) : (positiveSupport p).card ≤ k := by
  obtain ⟨hw',ho⟩ := (orbit12_dual (by linarith : 1 < α)).mp hp
  exact orbit12_small_cap hk hn hp.1 (gaussian_strong_min_shape ha hp.1 rfl ho.2.2)
    (hw'.trans_le hw)

theorem orbit12_rank_anti (ha : 1 < α) (hg : α ≤ γ) :
    rankU (γ-1) ≤ rankU (α-1) := by
  have ha0 := sub_pos.mpr ha
  have hh : α-1 ≤ γ-1 := sub_le_sub_right hg 1
  have hm := rankMean_pos (by decide : 0 < 1)
  unfold rankU rankR
  exact add_le_add (div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.mpr ha0) (sqrt_le_sqrt hh))
    (one_div_le_one_div_of_le (mul_pos ha0 hm) (mul_le_mul_of_nonneg_right hh hm.le))

theorem orbit12_cap_floor (hk : 0 < k) (hn : k ≤ n)
    (ha : 1 < α) (hg : α ≤ γ) (hw : w ≤ orbit11UniformWidth k)
    (hp : Orbit12Winner false γ w p) (hs : k < (positiveSupport p).card)
    (i : Fin n) (hi : 0 < p i) : orbit12Floor n (2*rankU (α-1)) ≤ p i := by
  have hg' := ha.trans_le hg
  obtain ⟨hw',ho⟩ := (orbit12_dual hg').mp hp
  have hne : ¬smallEnd p := fun h => hs.not_le (orbit12_small_cap hk hn hp.1 h (hw'.trans_le hw))
  obtain ⟨_,_,_,_,hf⟩ := rank_min_law hg' hp.1 rfl ho.2.2 hne
  refine le_trans ?_ ((orbit12_floor_le p (2*rankU (γ-1))).trans (hf i hi))
  have hu := orbit12_rank_anti ha hg
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gaussianPhi_pos _).le
    (gaussianPhi_mono (by linarith only [hu])) _) (by norm_num)

end Selection
