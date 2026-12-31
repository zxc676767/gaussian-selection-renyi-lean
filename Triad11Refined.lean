import Triad11Span

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {u : Fin n → ℝ} {α h : ℝ}

set_option maxHeartbeats 1200000 in
theorem gaussian_triad11_refined (hc : Sharp10Matched) (ha : 1 < α) (hu : α ≤ 1.25)
    (hp : Law u) (he : entropy α u = h)
    (hm : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u)
    (h3 : 2 < (positiveMasses u).card) :
    (positiveSupport u).card = 3 ∧
    1/37 < α-1 ∧ α < triadOrder-1/10^17 ∧
    binary10Edge α (4/5) < h ∧ h < log 3-0.0000000001 ∧
    ∃ x ∈ Ioo (0:ℝ) (16/9), ∃ y ∈ Ioo (0:ℝ) 4, x+y ∈ Ioo 0.0001 4.6 ∧
      ∃ a ∈ Icc (0:ℝ) (x+y), ¬Triad11Four (triad11Integral x y) a := by
  obtain ⟨v,hs,i,j,k,hj,hjk,hki,hmid,hv,ht⟩ := gaussian_triad11_points ha hp he hm h3
  obtain ⟨hb,ht'⟩ := hs.inter11_regular_triad ha hu hj hjk hki hmid hm
  obtain ⟨hn,_,hx',_⟩ := ht'
  obtain ⟨h0,hx,hy,_⟩ := hs.triad11_tilt ha hj hjk hki hmid hm
  obtain ⟨hy',hq9,hq,hch⟩ := hs.triad11_range ha hu hj hjk hki hmid hm
  have hspan := triad11_span (sub_pos.mpr ha) (by linarith only [hu]) hx hx' hy hy' hq9 hq hch
  rw [show -v k+(v k-v j) = -v j by ring] at hspan
  have hv' (l) (hl : 0 < u l) : v l ∈ Icc (- -v j) 0 := by rw [neg_neg];exact hv l hl
  have hg := triad11_width hp hn hv' (fun i hi => hs.mass i hi) ht
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have h1 := hs.ordered ha hk hki
  have h2 := hs.ordered ha hj hjk
  have hα : α < triadOrder-1/10^17 := by
    by_contra! hα
    exact h3.not_le (gaussian_triad11_band hc hα hu hp he hm)
  have hh : binary10Edge α (4/5) < h := by
    by_contra! hh
    exact h3.not_le (gaussian_triad11_low_entropy ha hu hp he hh hm)
  obtain ⟨a,ha',hf⟩ := ht.2
  have hl := triad11_lambda hc hp hn hi hk hj h0 h1 h2 ha'.1
  have hd := triad11_sign_failure (sub_pos.mpr ha) (by linarith only [hu]) hf
  refine ⟨hn,hb,hα,hh,(gaussian_triad11_support ha hp he hn hm h3).1,
    -v k,⟨hx,hx'⟩,v k-v j,⟨hy,hy'⟩,?_⟩
  rw [show -v k + (v k-v j) = -v j by ring]
  refine ⟨⟨hg,hspan⟩,a,ha',?_⟩
  rw [← triad11_integral hn hi hk hj h0 h1 h2]
  exact fun h4 => hd ⟨by linarith only [hl.1],hl.2.le,h4⟩

/-- A sufficient test over a fixed compact set of triples, with no
quantifier over alphabets, entropy levels, distributions or orders. -/
def Triad11Refined : Prop :=
  ∀ x ∈ Icc (0:ℝ) (16/9), ∀ y ∈ Icc (0:ℝ) 4, x+y ∈ Icc 0.0001 4.6 →
    ∀ a ∈ Icc (0:ℝ) (x+y), Triad11Four (triad11Integral x y) a

theorem gaussian_triad11_of_refined (hc : Sharp10Matched) (ht : Triad11Refined)
    (ha : 1 < α) (hu : α ≤ 1.25) (hp : Law u) (he : entropy α u = h)
    (hm : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    (positiveMasses u).card ≤ 2 := by
  by_contra! h3
  obtain ⟨_,_,_,_,_,x,hx,y,hy,hg,a,ha',hf⟩ := gaussian_triad11_refined hc ha hu hp he hm h3
  exact hf (ht x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hg) a ha')

end Selection
