import Triad11Rate
import Triad11Exclude
import Inter11Class

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open SharpGap
variable {n : ℕ} [NeZero n] {u v : Fin n → ℝ} {α h : ℝ}

/-- Three positive coordinates permit a uniform one-sided enlargement of the
order range for the local-minimum statement. This does not assert a wider
range of positivity for arbitrary secants. -/
theorem gaussian_triad11_band_three (hc : Sharp10Matched)
    (hα : triadOrder-1/10^17 ≤ α) (hp : Law u) (he : entropy α u = h)
    (hn : (positiveSupport u).card = 3)
    (hm : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    (positiveMasses u).card ≤ 2 := by
  have ha : 1 < α := by linarith only [triad_interval.1,hα]
  by_contra! h3
  obtain ⟨v,hs,i,j,k,hj,hjk,hki,hmid,hv,ht⟩ := gaussian_triad11_points ha hp he hm h3
  have hv' (l) (hl : 0 < u l) : v l ∈ Icc (- -v j) 0 := by
    rw [neg_neg]
    exact hv l hl
  have hg := triad11_width hp hn hv' (fun i hi => hs.mass i hi) ht
  have htop := (hs.triad11_tilt ha hj hjk hki hmid hm).1
  have hz : 0.0001 ≤ v i-v j := by linarith only [htop,hg]
  have hq := hs.triad11_rigidity hc (by linarith only [hα,triad_interval.1]) hn hj hjk hki
  linarith only [hq,hα,pow_le_pow_left₀ (by norm_num) hz 2]

theorem gaussian_triad11_band (hc : Sharp10Matched)
    (hα : triadOrder-1/10^17 ≤ α) (hu : α ≤ 1.25)
    (hp : Law u) (he : entropy α u = h)
    (hm : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    (positiveMasses u).card ≤ 2 := by
  have ha : 1 < α := by linarith only [triad_interval.1,hα]
  by_contra! h3
  obtain ⟨v,hs,i,j,k,hj,hjk,hki,hmid,_,_⟩ := gaussian_triad11_points ha hp he hm h3
  have hn := (hs.inter11_regular_triad ha hu hj hjk hki hmid hm).2.1
  exact (gaussian_triad11_band_three hc hα hp he hn hm).not_lt h3

theorem gaussian_triad11_high_entropy (ha : 1 < α) (hu : α ≤ 1.25)
    (hp : Law u) (he : entropy α u = h)
    (hh : log 3-0.0000000001 ≤ h)
    (hm : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    (positiveMasses u).card ≤ 2 := by
  by_contra! h3
  obtain ⟨v,hs,i,j,k,hj,hjk,hki,hmid,_,_⟩ := gaussian_triad11_points ha hp he hm h3
  have hn := (hs.inter11_regular_triad ha hu hj hjk hki hmid hm).2.1
  exact (gaussian_triad11_local_two ha hp he hn hh hm).not_lt h3

end Selection
