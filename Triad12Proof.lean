import Triad12Scalar
import Triad12Logistic
import Triad12Compare

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open Profiles
variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

set_option maxHeartbeats 2000000 in
theorem PriceSolution.triad12_test (hs : PriceSolution α h u c)
    (hw : Triad12Full) (ha : 1 < α) (hr : α-1 ≤ 1/8)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth (full10Face α h u) u) : False := by
  let p := log (u i/u k)
  let q := log (u k/u j)
  let x := -c k
  let y := c k-c j
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hne : i ≠ j := fun e => (hjk.trans hki).ne (congrArg u e.symm)
  have hik : i ≠ k := fun e => hki.ne (congrArg u e.symm)
  have hjk' : j ≠ k := fun e => hjk.ne (congrArg u e)
  have hp : 0 < p := log_pos ((one_lt_div hk).mpr hki)
  have hq : 0 < q := log_pos ((one_lt_div hj).mpr hjk)
  have hu : α ≤ 1.25 := by linarith only [hr]
  have hb := sub_pos.mpr ha
  have hu' : α-1 ≤ 1/4 := by linarith only [hr]
  obtain ⟨_,hN,h2,_⟩ := hs.inter11_regular_triad ha hu hj hjk hki hm hmin
  obtain ⟨htop,hx,hy,_,_,_,_,_,_,_,_,_,Λ,hΛ,hx',hy',_,hS,_⟩ :=
    hs.curve10_final_variation quad10_closed ha hj hjk hki hm hmin
  obtain ⟨_,h6,hj0,_⟩ := hs.anchor11_domain ha hu hj hjk hki hm hmin
  obtain ⟨_,_,_,_,hgap,_⟩ := hs.triad11_tilt ha hj hjk hki hm hmin
  have hbot : c j = -(x+y) := by unfold x y; ring
  have hW := hs.triad12_window hw hi hj hne htop hN hbot hj0
  have hlog := triad12_logistic hs.law hx hy hgap hW
  have hR := triad12_slope_right hb hr hq hΛ hy'
  obtain ⟨hr',hstat,hc⟩ := hs.anchor11_necessary ha hu hj hjk hki hm hmin
  have hc' := anchor11_chord hb hu' hp hq (by linarith only [h6]) hr' hstat hc
  refine triad12_impossible hy hq h6.le (gaussianM_pos hs.law c x) hS hR ?_ hlog
  rcases le_total q 4 with h|h
  · have hK := anchor11_small_total hu' hp h2 h hc'
    have hP := hs.triad12_odds_le ha hj hjk hki htop hN h2
    exact triad12_t_force hq h6.le h2 hy (by norm_num : (0:ℝ) < 1.275)
      (triad12_slope_left hb hr hp h2 hx hΛ hx' hP) hR (triad12_t_small h2 hq h hK)
  have hp' := anchor11_wide hu' hp h h6.le hc'
  have h1 : u i = u k * exp p := by
    unfold p
    rw [exp_log (div_pos hi hk),mul_div_cancel₀ _ hk.ne']
  have h3 : u j = u k * exp (-q) := by
    unfold q
    rw [exp_neg,exp_log (div_pos hk hj),inv_div,mul_div_cancel₀ _ hk.ne']
  have hn := sum_positiveSupport hs.law
  rw [anchor11_support hj hjk hki hN,Finset.sum_insert (by simp [hne,hik]),
    Finset.sum_insert (by simp [hjk'.symm]),Finset.sum_singleton,←add_assoc,h1,h3] at hn
  have hh := inter11_pair_estimate hs.law hi hk (hs.ordered ha hk hki)
  rw [←hs.mass i hi,←hs.mass k hk,h1,htop,zero_sub] at hh
  have hP := triad12_high hp hp' h hx hk hn hh
  exact triad12_t_force hq h6.le h2 hy (by norm_num : (0:ℝ) < 1.18)
    (triad12_slope_left hb hr hp h2 hx hΛ hx' hP) hR (triad12_t_large hp' hq h6.le)

theorem PriceSolution.triad12_exclusion (hs : PriceSolution α h u c)
    (hw : Triad12Full) (ha : 1 < α) (hr : α-1 ≤ 1/8)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h u) u) :
    (positiveMasses u).card ≤ 2 := by
  by_contra! h3
  obtain ⟨_,_,_,hj,hjk,hki,hmid⟩ :=
    (hs.full10_min_shape ha (hs.full10_window quad10_closed) hm).labels h3
  exact hs.triad12_test hw ha hr hj hjk hki hmid hm

end Selection
