import Orbit12Exchange
import Orbit12Chord

/-! A common comparison for the two sorted paths, expressed by a
pair of mass thresholds. It controls every power order above one,
as well as the derivative at a crossing. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} [NeZero n] {p q : Fin n → ℝ} {α γ : ℝ}

theorem orbit12_zero_le (i : Fin n) : 0 ≤ i := Fin.le_def.mpr (Nat.zero_le _)

structure Orbit12Spread (p q : Fin n → ℝ) : Prop where
  old : Law p
  new : Law q
  lead : p 0 < q 0
  span : ∃ E : ℝ, 0 < E ∧ E < p 0 ∧ ∀ F : ℝ → ℝ, StrictMonoOn F (Icc 0 E) →
    StrictAntiOn F (Icc E (p 0)) → StrictMonoOn F (Ici (p 0)) →
    ∑ i, F (p i) < ∑ i, F (q i)

theorem Orbit12Spread.orders (T : Orbit12Spread p q)
    (ha : 1 < α) (hg : α < γ) (he : entropy α q ≤ entropy α p) :
    entropy γ q < entropy γ p := by
  obtain ⟨E,hE,hA,hs⟩ := T.span
  obtain ⟨u,v,b,hu,hv,h1,h2,h3⟩ := orbit12_interp ha hg hE hA
  have h := hs _ h1 h2 h3
  simp only [orbit12Interp,Finset.sum_sub_distrib,←Finset.mul_sum,T.old.2,T.new.2] at h
  have hα := mul_le_mul_of_nonneg_left ((orbit12_power ha T.new T.old).mp he) hv.le
  by_contra! h'
  have hγ := mul_le_mul_of_nonneg_left ((orbit12_power (ha.trans hg) T.old T.new).mp h') hu.le
  linarith only [h,hα,hγ]

theorem orbit12_under (hp : Law p) (hq : Law q) (hs : Antitone p)
    (ht : p 0 < q 0) {E : ℝ} (he : ∀ i, q i < E → p i ≤ q i) : E < p 0 := by
  by_contra! h
  have hsum : ∑ i, p i < ∑ i, q i := by
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨0,Finset.mem_univ _,ht⟩
    rcases lt_or_ge (q i) E with hl|hl
    · exact he i hl
    exact (hs (orbit12_zero_le i)).trans (h.trans hl)
  rw [hp.2,hq.2] at hsum
  exact lt_irrefl _ hsum

theorem orbit12_interp_peak {E A : ℝ} {F : ℝ → ℝ}
    (hE : 0 < E) (hA : E < A) (h1 : StrictMonoOn F (Icc 0 E))
    (h2 : StrictAntiOn F (Icc E A)) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ A) :
    F x ≤ F E := by
  rcases le_total x E with h|h
  · exact h1.monotoneOn ⟨hx,h⟩ ⟨hE.le,le_rfl⟩ h
  exact h2.antitoneOn ⟨le_rfl,hA.le⟩ ⟨h,hx'⟩ h

end Selection
