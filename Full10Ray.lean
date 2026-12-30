import Slide10Reduction

/-! Cutoffs, including the entire line, with no a priori upper
bound on the translation or on the cutoff. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {x C a : ℝ} {S : Set ℝ}

theorem full10_law (hs : ∀ {a b : ℝ}, a ∈ S → a ≤ b → b ∈ S) (hc : 0 < C)
    (hx : 0 ≤ x) (hm : (∫ t, osc9Density x (slide10Ray S C) t) = 1)
    (h5 : cap10M x (slide10Ray S C) ≤ 5) : Cap10Law x (slide10Ray S C) := by
  have hn (a : ℝ) : 0 ≤ slide10Ray S C a := by
    unfold slide10Ray
    by_cases h : a ∈ S
    · rw [indicator_of_mem h]
      exact hc.le
    simp [indicator_of_not_mem h]
  refine ⟨hx,?_,hn,?_,hm,h5⟩
  · intro a b hab
    by_cases ha : a ∈ S
    · simp only [slide10Ray,indicator_of_mem ha,indicator_of_mem (hs ha hab),le_refl]
    exact (show slide10Ray S C a = 0 from indicator_of_not_mem ha _).trans_le (hn b)
  rintro a b c hab hbc ⟨u,hu',hp⟩
  have hv : u ∈ S := by
    by_contra h
    rw [slide10Ray,indicator_of_not_mem h] at hp
    exact (lt_irrefl _) hp
  have ha := hs hv hu'.le
  have hb := hs ha hab.le
  simp only [slide10Ray,indicator_of_mem ha,indicator_of_mem hb,indicator_of_mem (hs hb hbc.le),
    sub_self,zero_mul,le_refl]


def full10Density (x : ℝ) (S : Set ℝ) (C : ℝ) : ℝ → ℝ :=
  S.indicator (fun t => C*gaussianOmega t*gaussianPhi (t-x))

theorem full10_density (x : ℝ) (S : Set ℝ) (C : ℝ) :
    full10Density x S C = osc9Density x (slide10Ray S C) := by
  funext t
  unfold full10Density osc9Density slide10Ray
  by_cases h : t ∈ S
  · simp only [indicator_of_mem h]
    ring
  simp [indicator_of_not_mem h]

def Full10Conclusion (g : ℝ → ℝ) : Prop :=
  let m := ∫ t, g t * millsL t
  let Q := ∫ t, g t * millsQ t
  let R := ∫ t, g t * wr9R t
  0 < m ∧ R + m*Q - 2*Q^2/m < 0

theorem full10_upper (ht : Slide10Test) (hx : 0 ≤ x)
    (hs : ∀ {a b : ℝ}, a ∈ S → a ≤ b → b ∈ S) (hc : 0 < C)
    (hm : (∫ t, full10Density x S C t) = 1)
    (h5 : (∫ t, full10Density x S C t * millsL t) ≤ 5) :
    Full10Conclusion (full10Density x S C) := by
  rw [full10_density] at hm h5 ⊢
  have h := full10_law hs hc hx hm h5
  exact ⟨h.pos,slide10_strict_iff.mpr ht _ _ h⟩

theorem full10_cutoff (ht : Slide10Test) (hx : 0 ≤ x) (hc : 0 < C)
    (hm : (∫ t, full10Density x (Ici a) C t) = 1)
    (h5 : (∫ t, full10Density x (Ici a) C t * millsL t) ≤ 5) :
    Full10Conclusion (full10Density x (Ici a) C) :=
  full10_upper ht hx (fun h e => le_trans h e) hc hm h5

theorem full10_line (ht : Slide10Test) (hx : 0 ≤ x) (hc : 0 < C)
    (hm : (∫ t, C*gaussianOmega t*gaussianPhi (t-x)) = 1)
    (h5 : (∫ t, C*gaussianOmega t*gaussianPhi (t-x)*millsL t) ≤ 5) :
    Full10Conclusion (fun t => C*gaussianOmega t*gaussianPhi (t-x)) := by
  have he : full10Density x univ C = fun t => C*gaussianOmega t*gaussianPhi (t-x) := by
    simp [full10Density]
  rw [← he]
  exact full10_upper ht hx (fun _ _ => mem_univ _) hc
    (by rw [he]; exact hm) (by rw [he]; exact h5)

end Selection
