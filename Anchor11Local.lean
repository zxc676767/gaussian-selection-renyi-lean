import Anchor11Entropy
import Sweep11End
import Cone11Region
import Triad11Floor

/-! A uniform exclusion on every positive face at and below the binary entropy anchor. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open Profiles SharpGap
variable {β p q r D m : ℝ}

theorem anchor11_retain (hm : 1 ≤ m) (hd : 0 < D)
    (he : (chordF β q + r^2/chordF β p)*D ≤ (1+r)^2*D/m) :
    chordF β q + r^2/chordF β p ≤ (1+r)^2 := by
  have h := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg (1+r)) hd.le)
    zero_lt_one hm
  rw [div_one] at h
  exact le_of_mul_le_mul_right (he.trans h) hd

variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

set_option maxHeartbeats 1600000 in
theorem PriceSolution.anchor11_necessary (hs : PriceSolution α h u c)
    (ha : 1 < α) (hu : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth (full10Face α h u) u) :
    let β := α-1
    let p := log (u i/u k)
    let q := log (u k/u j)
    let r := (c k-c j)/(-c k)
    0 < r ∧ 1-exp (-(β*q)) = r*(exp (β*p)-1) ∧
      chordF β q+r^2/chordF β p ≤ (1+r)^2 := by
  have hm' := (hs.tail11_regular ha hu hj hjk hki hm hmin).2.1
  have hsign : ∀ s ∈ Ioo 0 (-c k + (c k-c j)), 0 < regMargin (gaussianM u c) (α-1) s := by
    rw [show -c k + (c k-c j) = -c j by ring]
    exact fun s hsi => hm' _ s (Ioo_subset_Icc_self hsi)
  obtain ⟨_,hx,hy,hm1,_,_,_,_,_,_,_,_,Λ,hΛ,hx',hy',_,_,_,ht,_⟩ :=
    hs.curve10_final_variation quad10_closed ha hj hjk hki hm hmin
  have hb := sub_pos.mpr ha
  have hp := log_pos ((one_lt_div (hj.trans hjk)).mpr hki)
  have hq := log_pos ((one_lt_div hj).mpr hjk)
  obtain ⟨_,_,_,hl,hr,_⟩ := hs.triad11_tilt ha hj hjk hki hm hmin
  obtain ⟨hd,_,hbound⟩ := reg_gaussian hs.law hx hy hb hp hq hl hr hx' hy' hsign
  refine ⟨div_pos hy hx,?_,anchor11_retain hm1 (sub_pos.mpr hd) (hbound.trans ht)⟩
  apply mul_left_cancel₀ hΛ.ne'
  rw [← hy',mul_left_comm,← hx',mul_left_comm _ (α-1),div_mul_cancel₀ _ hx.ne']

theorem gaussian_anchor11_q (ha : 1 < α) (hu : α ≤ 1.25) (hp : Law u) (he : entropy α u = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h u) u)
    (h3 : 2 < (positiveMasses u).card) (hh : h ≤ log 2 + u j/100)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i) :
    log (u k/u j) < 21/4 := by
  obtain ⟨_,_,_,hN,_⟩ := gaussian_cone11_window ha hu hp he hm h3
  have hmid (l) (hl : 0 < u l) (hli : l ≠ i) (hlj : l ≠ j) : u l = u k := by
    have hs := mem_positiveSupport.mpr hl
    rw [anchor11_support hj hjk hki hN] at hs
    simp only [Finset.mem_insert,Finset.mem_singleton,hli,hlj,false_or,or_false] at hs
    exact congrArg u hs
  obtain ⟨c,hs⟩ := curve10_face_solution ha hp he hm
  obtain ⟨hr,hstat,hc⟩ := hs.anchor11_necessary ha hu hj hjk hki hmid hm
  have h9 := hs.tail11_nine ha hu hj hjk hki hmid hm
  have hP := log_pos ((one_lt_div (hj.trans hjk)).mpr hki)
  by_contra! hq
  have hg := anchor11_small_gap (sub_pos.mpr ha) (by linarith only [hu])
    hP hq h9.le hr hstat hc
  linarith only [anchor11_entropy ha hu hp hj hjk hki hN hq hg,he,hh,hj]

end Selection
