import Bound11Closed
import Inter11Class
import Orbit11Exception
import Full10Closed

/-! Uniform elimination of all but the three-label case, with explicit
constants and a description of the two sorted endpoint laws. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n r : ℕ} {α h : ℝ} {p q : Fin n → ℝ}

/-- P includes every uniform boundary, also the singleton. -/
def List12P (α h : ℝ) (p : Fin n → ℝ) :=
  Law p ∧ entropy α p = h ∧ smallEnd p ∧ Antitone p

/-- The strict branch of Q padded to n labels. The uniform endpoint is P. -/
def List12Q (r : ℕ) (α h : ℝ) (p : Fin n → ℝ) :=
  p ∈ twoList n α h ∧ TwoPattern p 1 (r-1)

theorem list12_p_unique (hn : 0 < n) (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    ∃! p : Fin n → ℝ, List12P α h p := unique_P hn ha hh

theorem list12_q_unique (ha : 1 < α) (hr : 1 < r) (hrn : r ≤ n)
    (hh : 0 < h) (hu : h < log r) :
    ∃! p : Fin n → ℝ, List12Q r α h p := by
  have hi : twoIndex n h (1,r) := by
    refine ⟨Nat.zero_lt_one,hr.le,hrn,Or.inr ⟨?_,hu⟩⟩
    simpa using hh
  exact twoIndex_realized ha hi

theorem List12P.support (hP : List12P α h p) (ha : 1 < α) :
    (positiveSupport p).card = ⌈exp h⌉₊ :=
  smallEnd_support ha hP.1 hP.2.1 hP.2.2.1

theorem List12Q.support (hQ : List12Q r α h p) (hr : 1 < r) :
    (positiveSupport p).card = r :=
  hQ.2.support_card.trans (by omega)

variable [NeZero n]

/-- The numerical constants do not depend on n, on the number of zeros,
or on how close the entropy is to an integral logarithm. -/
theorem list12_levels (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p)
    (hr : 3 < (positiveSupport p).card ∨ α-1 ≤ 1/37 ∨ triadOrder ≤ α ∨
      h ≤ binary10Edge α binary10C ∨ log 3 ≤ h) :
    (positiveMasses p).card ≤ 2 := by
  rcases le_or_gt triadOrder α with ht|ht
  · exact gaussian_bound11_faces ht hp he (Or.inl hm)
  refine gaussian_inter11_mid_two ha (by linarith only [ht,triad_interval.2]) hp he ?_ hm
  rcases hr with hs|hb|ht'|hh|hh
  · exact Or.inr (Or.inl hs)
  · exact Or.inl hb
  · exact (ht.not_le ht').elim
  · exact Or.inr (Or.inr (Or.inl hh))
  exact Or.inr (Or.inr (Or.inr hh))

theorem list12_row (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p)
    (h2 : (positiveMasses p).card ≤ 2) :
    smallEnd p ∨ ∃ l : ℕ, 1 < l ∧ TwoPattern p 1 l := by
  obtain ⟨k,l,hk,_,x,z,hxz⟩ := massPattern_small hp h2
  rcases le_or_gt l 1 with hl|hl
  · exact Or.inl ⟨k,l,hk,hl,x,z,hxz⟩
  obtain ⟨_,hr⟩ := (theorem21 ha hp he).minimum hm
  have L := orbit11_two hk (zero_lt_one.trans hl) hxz
  have hrow := L.row (upper := false) hr
  simp only [Orbit11Row,Bool.false_eq_true,if_false] at hrow
  have h1 := hrow.1.resolve_right hl.ne'
  subst k
  exact Or.inr ⟨l,hl,x,z,hxz⟩

theorem list12_local (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hs : Antitone p) (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p)
    (h2 : (positiveMasses p).card ≤ 2) :
    let r := (positiveSupport p).card
    (List12P α h p ∧ ∀ q : Fin n → ℝ, List12P α h q → q = p) ∨
    (2 < r ∧ r ≤ n ∧ 0 < h ∧ h < log r ∧ List12Q r α h p ∧
      ∀ q : Fin n → ℝ, List12Q r α h q → q = p) := by
  intro r
  rcases list12_row ha hp he hm h2 with hc|⟨l,hl,ht⟩
  · have hP : List12P α h p := ⟨hp,he,hc,hs⟩
    have hh : h ∈ Icc 0 (log n) :=
      ⟨(entropy_nonneg hp ha).trans_eq he,he.symm.trans_le (entropy_le_log hp ha)⟩
    exact Or.inl ⟨hP,fun _ hq => (list12_p_unique (NeZero.pos n) ha hh).unique hq hP⟩
  have hr : r = 1+l := ht.support_card
  have hi := twoIndex_of_pattern ha hp he ht (by decide)
  change 0 < (1:ℕ) ∧ 1 ≤ 1+l ∧ 1+l ≤ n ∧
    ((1 = 1+l ∧ h = log (1:ℕ)) ∨ (log (1:ℕ) < h ∧ h < log ((1+l:ℕ):ℝ))) at hi
  have hhi := hi.2.2.2.resolve_left (by omega)
  have hh : 0 < h := by simpa using hhi.1
  have hQ : List12Q r α h p := ⟨⟨hp,he,h2,hs⟩,by rw [hr,Nat.add_sub_cancel_left];exact ht⟩
  have htop : h < log r := by rw [hr]; exact hhi.2
  have hrn : r ≤ n := hr.trans_le hi.2.2.1
  refine Or.inr ⟨by omega,hrn,hh,htop,hQ,?_⟩
  exact fun _ hq => (list12_q_unique ha (by omega : 1 < r) hrn hh htop).unique hq hQ

/-- Theorem 71, with r₀ = 3 and ε₀ = 1/37, including the right
endpoint of the small-order interval. Uniqueness is within the
specified sorted family at the same entropy. -/
theorem theorem71 (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hs : Antitone p)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p)
    (hr : 3 < (positiveSupport p).card ∨ α-1 ≤ 1/37) :
    let r := (positiveSupport p).card
    (List12P α h p ∧ ∀ q : Fin n → ℝ, List12P α h q → q = p) ∨
    (2 < r ∧ r ≤ n ∧ 0 < h ∧ h < log r ∧ List12Q r α h p ∧
      ∀ q : Fin n → ℝ, List12Q r α h q → q = p) := by
  have hl : IsLocalMinOn gaussianWidth (full10Face α h p) p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  exact list12_local ha hp he hs hl (list12_levels ha hp he hl (hr.imp_right Or.inl))

end Selection
