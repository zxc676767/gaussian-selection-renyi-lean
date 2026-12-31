import Triad11Narrow
import Triad11Refined
import Anchor11Final
import Inter11FourHalf

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {u : Fin n → ℝ} {α h : ℝ}

/-- Three evaluations of the *same* kernel that occurs in the four inequalities. -/
def Focus11Box (x y : ℝ) : Prop :=
  let J := triad11Integral x y
  let q := log (J (-x) / J (-(x+y)))
  x ∈ Ioo (0:ℝ) (16/9) ∧ y ∈ Ioo (0:ℝ) 4 ∧ x+y ∈ Ioo 0.006 4 ∧
    0.001 < J (-(x+y)) ∧ log (J 0 / J (-x)) < 2 ∧ q < 6 ∧
    (21/4 ≤ q → J 0 < 1.25 * J (-x))

set_option maxHeartbeats 1600000 in
theorem gaussian_focus11_box (hc : Sharp10Matched) (ha : 1 < α) (hu : α ≤ 1.25)
    (hp : Law u) (he : entropy α u = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h u) u)
    (h3 : 2 < (positiveMasses u).card) :
    ∃ x y, Focus11Box x y ∧
      (α ≤ 1.1 → log (triad11Integral x y (-x) / triad11Integral x y (-(x+y))) < 4.5) ∧
      (21/4 ≤ log (triad11Integral x y (-x) / triad11Integral x y (-(x+y))) →
          h ∈ Ioo (log 2 + 0.00001) (log 2 + 0.017)) ∧
      ∃ a ∈ Icc (0:ℝ) (x+y), ¬Triad11Four (triad11Integral x y) a := by
  obtain ⟨v,hs,i,j,k,hj,hjk,hki,hmid,_,ht⟩ := gaussian_triad11_points ha hp he hm h3
  obtain ⟨_,hn,hp',hx',_⟩ := hs.inter11_regular_triad ha hu hj hjk hki hmid hm
  obtain ⟨h0,hx,hy,_⟩ := hs.triad11_tilt ha hj hjk hki hmid hm
  obtain ⟨hspan,hq,hz,hhigh⟩ := hs.anchor11_domain ha hu hj hjk hki hmid hm
  have hg := hs.triad11_narrow ha hn hj hjk hki h0 ht
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have h1 := hs.ordered ha hk hki
  have h2 := hs.ordered ha hj hjk
  obtain ⟨a,ha',hf⟩ := ht.2
  have hl := triad11_lambda hc hp hn hi hk hj h0 h1 h2 ha'.1
  have hd := triad11_sign_failure (sub_pos.mpr ha) (by linarith only [hu]) hf
  have htop : gaussianJ u v 0 = u i := by rw [← h0];exact (hs.mass i hi).symm
  refine ⟨-v k,v k-v j,?_⟩
  unfold Focus11Box
  dsimp only
  rw [← triad11_integral hn hi hk hj h0 h1 h2,
    show -v k+(v k-v j) = -v j by ring,neg_neg,neg_neg,htop,← hs.mass k hk,← hs.mass j hj]
  refine ⟨⟨⟨hx,hx'⟩,⟨hy,by linarith only [hx,hspan]⟩,⟨hg,hspan⟩,
    hz,hp',hq,fun h => (hhigh h).2⟩,?_,fun h => (hhigh h).1,a,ha',?_⟩
  · exact fun hb => hs.inter11_four_half ha hb hj hjk hki hmid hm
  exact fun h4 => hd ⟨by linarith only [hl.1],hl.2.le,h4⟩

end Selection
