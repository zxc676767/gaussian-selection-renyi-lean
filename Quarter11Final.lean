import Quarter11Station
import Quarter11Orbits
import Quarter11Closed

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open SharpGap

variable {n k l m : ℕ} {p v : Fin n → ℝ} {i j a : Fin n} {z α β h u : ℝ}

/-- The specified three labels can be any distinct supported indices. -/
theorem lemma196 (hp : Law p) (hb : 1/4 ≤ β)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p a)
    (hij : i ≠ j) (hik : i ≠ a) (hjk : j ≠ a) (hz : z ≤ (v i+v j+v a)/3) :
    StrictMonoOn (fun t => deriv (fun x => gaussianJ p v x ^ β) (z+t) / (1-83*t^2/2000))
      (Icc (-3:ℝ) 3) := by
  simp_rw [show ∀ t : ℝ, 1-83*t^2/2000 = 1-0.083*t^2/2 by intro t; ring]
  exact quarter11_ratio_triple quarter11_closed hp (by linarith) hi hj hk hij hik hjk (by linarith)

theorem lemma196_secant (hp : Law p) (ha : 1.25 ≤ α)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p a)
    (hij : i ≠ j) (hik : i ≠ a) (hjk : j ≠ a)
    (h1 : v j ≤ v i) (h2 : v a ≤ v j) (h3 : v a < v i) :
    0 < divided (scorePower p v α) (v i) (v j) - divided (scorePower p v α) (v j) (v a) :=
  quarter11_secant quarter11_closed hp ha hi hj hk hij hik hjk h1 h2 h3

theorem PriceSolution.lemma196_two (hs : PriceSolution α h p v) (ha : 1.25 ≤ α) :
    (positiveMasses p).card ≤ 2 :=
  hs.quarter11_two quarter11_closed ha

theorem lemma196_no_root (ha : 1.25 ≤ α) (R : Orbit11Root k l m α h u) : l = 0 :=
  orbit11_never_three R (by linarith) (fun hp => hp.lemma196_two ha)

variable [NeZero n]

theorem lemma196_iff (ha : 1.25 ≤ α) (hp : Law p) (he : entropy α p = h) :
    (IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} p ↔ smallEnd p) ∧
    (0 < h → (IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} p ↔
      (∀ i, 0 < p i) ∧ rankUpper p)) :=
  ⟨quarter11_phase_min_iff (by linarith) quarter11_closed ha hp he,
    fun hh => quarter11_phase_max_iff (by linarith) hh quarter11_closed ha hp he⟩

theorem lemma196_P (ha : 1.25 ≤ α) (hh : h ∈ Icc 0 (log n)) :
    ∃ P : Fin n → ℝ, Law P ∧ entropy α P = h ∧ Antitone P ∧
      (positiveSupport P).card = ⌈exp h⌉₊ ∧
      (TwoPattern P ⌈exp h⌉₊ 0 ∨ TwoPattern P (⌈exp h⌉₊-1) 1) ∧
      IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} P ∧
      ∀ q : Fin n → ℝ,
        (Law q ∧ entropy α q = h ∧ IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q) ↔
          ∃ σ : Equiv.Perm (Fin n), q = P ∘ σ :=
  quarter11_phase_min_P (by linarith) quarter11_closed ha hh

theorem lemma196_Q (ha : 1.25 ≤ α) (hh : 0 < h) (hu : h < log n) :
    ∃ Q ∈ fullList n α h, TwoPattern Q 1 (n-1) ∧
      ∀ p : Fin n → ℝ,
        (Law p ∧ entropy α p = h ∧ IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} p) ↔
          ∃ σ : Equiv.Perm (Fin n), p = Q ∘ σ :=
  quarter11_phase_max_Q (by linarith) hh hu quarter11_closed ha

end Selection
