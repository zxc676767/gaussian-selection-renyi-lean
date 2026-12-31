import Triad11Lambda
import Triad11Band
import Triad11Floor

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

/-- The common score after anchoring the highest of three prices at zero.
Its parameters are the consecutive price gaps in decreasing order. -/
def triad11Integral (x y z : ℝ) : ℝ :=
  ∫ t, gaussianPhi t * (gaussianPhi (t+x) * gaussianPhi (t+(x+y))) * gaussianOmega (t-z)

/-- Four explicit inequalities, independent of the Rényi order. -/
def Triad11Four (J : ℝ → ℝ) (a : ℝ) : Prop :=
  let q := triad11Q J a
  let r := triad11R J a
  let s := triad11U J a
  let t := triad11V J a
  let l := 1-q
  let C := triad11P3 0 q r
  let D := -triad11P4 0 q r s
  let E := triad11P5 0 q r s t
  (3*l)^2 < 8*C ∧
  (6*C-3*l-6*l^2)^2 < 4*(2+l)*(C-D) ∧
  0 < 2+l+23*C-56*l^2 ∧
  (11*C-3*l-8*D-(10-28*l)*l^2)^2 <
    4*(2+l+23*C-56*l^2)*(C-2*D+E)

variable {n : ℕ} {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

theorem triad11_integral (hn : (positiveSupport u).card = 3)
    (hi : 0 < u i) (hj : 0 < u j) (hk : 0 < u k) (h0 : c i = 0)
    (h1 : c j < c i) (h2 : c k < c j) :
    gaussianJ u c = triad11Integral (-c j) (c j-c k) := by
  have hij : i ≠ j := fun e => h1.ne (congrArg c e.symm)
  have hik : i ≠ k := fun e => (h2.trans h1).ne (congrArg c e.symm)
  have hjk : j ≠ k := fun e => h2.ne (congrArg c e.symm)
  funext z
  unfold gaussianJ gaussianK triad11Integral
  rw [tri8_support hn hi hj hk hij hik hjk]
  simp only [Finset.prod_insert,Finset.mem_insert,Finset.mem_singleton,hij,hik,hjk,or_self,
    not_false_eq_true,Finset.prod_singleton,h0,sub_zero,
    show -c j+(c j-c k) = -c k by ring]
  simp only [sub_eq_add_neg]

variable [NeZero n]

set_option maxHeartbeats 1200000 in
theorem gaussian_triad11_compact (hc : Sharp10Matched) (ha : 1 < α) (hu : α ≤ 1.25)
    (hp : Law u) (he : entropy α u = h)
    (hm : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u)
    (h3 : 2 < (positiveMasses u).card) :
    (positiveSupport u).card = 3 ∧
    1/37 < α-1 ∧ α < triadOrder-1/10^17 ∧
    binary10Edge α (4/5) < h ∧ h < log 3-0.0000000001 ∧
    ∃ x ∈ Ioo (0:ℝ) (16/9), ∃ y ∈ Ioo (0:ℝ) 8, 0.0001 < x+y ∧
      ∃ a ∈ Icc (0:ℝ) (x+y), ¬Triad11Four (triad11Integral x y) a := by
  obtain ⟨v,hs,i,j,k,hj,hjk,hki,hmid,hv,ht⟩ := gaussian_triad11_points ha hp he hm h3
  obtain ⟨hb,ht'⟩ := hs.inter11_regular_triad ha hu hj hjk hki hmid hm
  obtain ⟨hn,_,hx',_,hy',_⟩ := ht'
  obtain ⟨h0,hx,hy,_⟩ := hs.triad11_tilt ha hj hjk hki hmid hm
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
  refine ⟨hg,a,ha',?_⟩
  rw [← triad11_integral hn hi hk hj h0 h1 h2]
  exact fun h4 => hd ⟨by linarith only [hl.1],hl.2.le,h4⟩

/-- A sufficient test over a fixed compact set of triples, with no
quantifier over alphabets, entropy levels, distributions or orders. -/
def Triad11Compact : Prop :=
  ∀ x ∈ Icc (0:ℝ) (16/9), ∀ y ∈ Icc (0:ℝ) 8, 0.0001 ≤ x+y →
    ∀ a ∈ Icc (0:ℝ) (x+y), Triad11Four (triad11Integral x y) a

theorem gaussian_triad11_of_compact (hc : Sharp10Matched) (ht : Triad11Compact)
    (ha : 1 < α) (hu : α ≤ 1.25) (hp : Law u) (he : entropy α u = h)
    (hm : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    (positiveMasses u).card ≤ 2 := by
  by_contra! h3
  obtain ⟨_,_,_,_,_,x,hx,y,hy,hg,a,ha',hf⟩ := gaussian_triad11_compact hc ha hu hp he hm h3
  exact hf (ht x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy) hg.le a ha')

end Selection
