import Orbit12Uniform
import MaxFaceBox

/-! A necessary inversion at equal width. On moving from p to a
different law of the same width on the same face or a subface, some
strict gain must come from a smaller mass than some strict loss. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} [NeZero n] {p q c : Fin n → ℝ} {r : Fin n → Fin n}

theorem orbit12_face_strict (hp : Law p) (hq : Law q)
    (hr : Active p r) (hc : maxFaceOpt r (p,c)) (hne : p ≠ q)
    (hs : ∀ k, 0 < q k → 0 < p k) (hw : gaussianWidth p ≤ gaussianWidth q) :
    ∑ k, q k * c k < ∑ k, p k * c k := by
  let u := ((1:ℝ)/2) • p + ((1:ℝ)/2) • q
  have h0 := half_pos (zero_lt_one : (0:ℝ) < 1)
  have hu : Law u := (gaussianWidth_strictConcave n).1 hp hq h0.le h0.le (by norm_num)
  have hus : ∀ k, 0 < u k → 0 < p k := by
    intro k hk
    by_contra! h
    have hp' := le_antisymm h (hp.1 k)
    have hq' := le_antisymm (le_of_not_gt (mt (hs k) (not_lt.mpr h))) (hq.1 k)
    simp [u,hq',hp'] at hk
  have hs' : gaussianWidth u + ∑ i, u i*c i ≤ gaussianWidth p + ∑ i, p i*c i := by
    have h := width_le_containing_face (canonical_scores n).1 hu hr hus c
    rw [hc.attain hp hr,gaussianFaceCost,cost,sub_add_cancel]
    exact le_sub_iff_add_le.mp h
  have ht := (gaussianWidth_strictConcave n).2 hp hq hne h0 h0 (by norm_num)
  simp only [smul_eq_mul] at ht
  have hsum : ∑ k, u k*c k = (1:ℝ)/2*(∑ k, p k*c k) + (1:ℝ)/2*(∑ k, q k*c k) := by
    simp only [u,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      Finset.sum_add_distrib,Finset.mul_sum]
  rw [hsum] at hs'
  unfold u at hs'
  linarith only [ht,hs',hw]

theorem orbit12_exchange_le (hp : Law p) (hq : Law q) (hne : p ≠ q)
    (hs : ∀ k, 0 < q k → 0 < p k) (hw : gaussianWidth p ≤ gaussianWidth q) :
    ∃ i j, p i < q i ∧ q j < p j ∧ p i < p j := by
  obtain ⟨r,hr⟩ := active_exists hp
  obtain ⟨c,hc⟩ := face_minimum (canonical_scores n).1 (canonical_scores n).2.1 hp hr
  have ht := orbit12_face_strict hp hq hr hc hne hs hw
  let S := Finset.univ.filter fun i => p i < q i
  have hm (i) : i ∈ S ↔ p i < q i := by simp [S]
  have hn : S.Nonempty := by
    by_contra h
    have hle (i) : q i ≤ p i := le_of_not_gt fun he => h ⟨i,(hm i).mpr he⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have hsum := Finset.sum_lt_sum (s := Finset.univ) (f := q) (g := p)
      (fun j _ => hle j) ⟨i,Finset.mem_univ _,(hle i).lt_of_ne hi.symm⟩
    rw [hp.2,hq.2] at hsum
    exact lt_irrefl _ hsum
  obtain ⟨i,hi,hl⟩ := Finset.exists_min_image S p hn
  have hi' := (hm i).mp hi
  have hi0 := hs i ((hp.1 i).trans_lt hi')
  by_contra! h
  have hsum : ∑ k, p k*(c k-c i) ≤ ∑ k, q k*(c k-c i) := by
    apply Finset.sum_le_sum
    intro k _
    rcases lt_trichotomy (p k) (q k) with hlt|he|hgt
    · have hle := gaussian_face_price_le hr hc hi0 (hl k ((hm k).mpr hlt))
      exact mul_le_mul_of_nonneg_right hlt.le (sub_nonneg.mpr hle)
    · rw [he]
    have hle := gaussian_face_price_le hr hc ((hq.1 k).trans_lt hgt) (h i k hi' hgt)
    exact mul_le_mul_of_nonpos_right hgt.le (sub_nonpos.mpr hle)
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hp.2,hq.2] at hsum
  linarith only [ht,hsum]

theorem orbit12_exchange (hp : Law p) (hq : Law q) (hne : p ≠ q)
    (hs : ∀ k, 0 < q k → 0 < p k) (hw : gaussianWidth p = gaussianWidth q) :
    ∃ i j, p i < q i ∧ q j < p j ∧ p i < p j :=
  orbit12_exchange_le hp hq hne hs hw.le

end Selection
