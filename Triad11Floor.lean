import Triad11Small
import Triad11Witness
import Inter11Class
import Inter11Regular

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open Profiles
variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

set_option maxHeartbeats 1600000 in
theorem PriceSolution.triad11_mass_cap (hs : PriceSolution α h u c)
    (ha : 1 < α) (hu : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    u i < 4/5 := by
  obtain ⟨_,hreg⟩ := hs.inter11_regular_triad ha hu hj hjk hki hm hmin
  have hpp := hreg.2.1
  have hv : gaussianM u c (-c j) ≤ 5 ∨ 5/4 ≤ gaussianM u c (-c j)-(-c j) := by
    rcases le_total α 1.1 with hal|hal
    · by_contra! h
      exact hs.inter11_endpoint ha hal hj hjk hki hm hmin h.1.le h.2.le
    obtain ⟨_,hhi,_⟩ := hs.reg_face ha hu hj hjk hki hm hmin
    exact (hhi hal).2.2.2.imp (fun h => h.le) (fun h => h.le)
  have hsign : ∀ s ∈ Ioo 0 (-c k + (c k-c j)), 0 < regMargin (gaussianM u c) (α-1) s := by
    rw [show -c k + (c k-c j) = -c j by ring]
    intro s hsi
    have hh := hs.inter11_regular_sign hv hsi.1.le hsi.2.le
    unfold regMargin
    linarith only [hh,sq_nonneg ((α-1)*(gaussianM u c s)^2-deriv (gaussianM u c) s)]
  obtain ⟨_,hx,hy,hm1,_,_,_,_,_,_,_,_,Λ,hΛ,hx',hy',_,_,_,ht,_⟩ :=
    hs.curve10_final_variation quad10_closed ha hj hjk hki hm hmin
  have hb := sub_pos.mpr ha
  have hp := log_pos ((one_lt_div (hj.trans hjk)).mpr hki)
  have hq := log_pos ((one_lt_div hj).mpr hjk)
  obtain ⟨_,_,_,hl,hr,_⟩ := hs.triad11_tilt ha hj hjk hki hm hmin
  obtain ⟨hd,_,hbound⟩ := reg_gaussian hs.law hx hy hb hp hq hl hr hx' hy' hsign
  have hch := triad11_chord hb hp hm1 (sub_pos.mpr hd) (hbound.trans ht)
  apply triad11_mass hs.law hj hjk hki
  refine triad11_small_angle hb (by linarith only [hu]) hp hpp hq (div_pos hy hx) ?_ hch
  apply mul_left_cancel₀ hΛ.ne'
  rw [← hy',mul_left_comm,← hx',mul_left_comm _ (α-1),div_mul_cancel₀ _ hx.ne']

theorem gaussian_triad11_low_entropy (ha : 1 < α) (hu : α ≤ 1.25)
    (hp : Law u) (he : entropy α u = h) (hh : h ≤ binary10Edge α (4/5))
    (hm : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    (positiveMasses u).card ≤ 2 := by
  by_contra! h3
  obtain ⟨v,hs,i,j,k,hj,hjk,hki,hmid,_⟩ := gaussian_triad11_tilt ha hp he hm h3
  have hmax (l : Fin n) : u l ≤ u i := by
    by_cases hli : l = i
    · exact le_of_eq (congrArg u hli)
    by_cases hlj : l = j
    · exact (congrArg u hlj).trans_le (hjk.trans hki).le
    rcases lt_or_ge 0 (u l) with hl'|hl'
    · exact (hmid l hl' hli hlj).trans_le hki.le
    exact hl'.trans (hj.trans (hjk.trans hki)).le
  have hc := hs.triad11_mass_cap ha hu hj hjk hki hmid hm
  have hx := binary10_entropy ha hp i hmax hc (by norm_num) (by norm_num)
  exact hh.not_lt (hx.trans_eq he)

end Selection
