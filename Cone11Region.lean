import Cone11Four
import Tail11Regular
import Inter11Slice

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open Profiles
variable {n : ℕ} [NeZero n] {u : Fin n → ℝ} {α h : ℝ}

/-- All statements refer to one price vector and one ordering of the three labels. -/
def Cone11Window (α h : ℝ) (p : Fin n → ℝ) : Prop :=
  1/37 < α-1 ∧ binary10Edge α binary10C < h ∧ h < log 3 ∧
  (positiveSupport p).card = 3 ∧
  ∃ c : Fin n → ℝ, ∃ i j k : Fin n,
    let M := gaussianM p c
    let x := -c k
    let y := c k-c j
    PriceSolution α h p c ∧ 0 < p j ∧ p j < p k ∧ p k < p i ∧
    c i = 0 ∧ x ∈ Ioo (0:ℝ) (16/9) ∧ y ∈ Ioo (0:ℝ) 4 ∧
    log (p i/p k) < 2 ∧ log (p k/p j) < 9 ∧ (α ≤ 1.1 → log (p k/p j) < 6) ∧
    (∀ s ∈ Icc 0 (x+y), M s * deriv (deriv M) s < 2*(deriv M s)^2) ∧
    (∀ b : ℝ, ∀ s ∈ Icc 0 (x+y), 0 < regMargin M b s) ∧
    (∀ b : ℝ, ¬regFailure p c b (x+y)) ∧ Curve10Variation p c α i j k

theorem gaussian_cone11_window (ha : 1 < α) (hu : α ≤ 1.25)
    (hp : Law u) (he : entropy α u = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h u) u)
    (h3 : 2 < (positiveMasses u).card) : Cone11Window α h u := by
  have hh := mt (fun H => gaussian_inter11_mid_two ha hu hp he H hm) h3.not_le
  push_neg at hh
  obtain ⟨c,hs⟩ := curve10_face_solution ha hp he hm
  obtain ⟨i,j,k,hj,hjk,hki,hmid⟩ :=
    (hs.full10_min_shape ha (hs.full10_window quad10_closed) hm).labels h3
  obtain ⟨hb,hw⟩ := hs.inter11_regular_triad ha hu hj hjk hki hmid hm
  obtain ⟨ht,hv⟩ := hs.curve10_final_variation quad10_closed ha hj hjk hki hmid hm
  have hr := hs.tail11_regular ha hu hj hjk hki hmid hm
  dsimp only at hr
  rw [show -c j = -c k+(c k-c j) by ring] at hr
  exact ⟨hb,hh.2.2.1,hh.2.2.2,hw.1,c,i,j,k,hs,hj,hjk,hki,ht,
    ⟨hv.1,hw.2.2.1⟩,⟨hv.2.1,hs.cone11_four ha hu hj hjk hki hmid hm⟩,hw.2.1,
    hs.tail11_nine ha hu hj hjk hki hmid hm,
    fun hh => hs.inter11_six ha hh hj hjk hki hmid hm,hr.1,hr.2.1,hr.2.2,hv⟩

end Selection
