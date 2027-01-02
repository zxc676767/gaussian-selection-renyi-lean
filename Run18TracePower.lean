import Run18TraceSplit
import Run18TraceHead

/-! Comparison with the binary law for every order strictly above one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {ψ : ℝ → ℝ} {p : Fin n → ℝ} {u a : ℝ}

theorem trace18_corrected (hs : Trace18 ψ) (hp : Law p) (ha : 1 < a)
    (hu : u ∈ Ioo (0:ℝ) (1/2)) (i : Fin n) (hi : 1-p i ∈ Ioc (0:ℝ) u) :
    ∃ c : ℝ, 0 < c ∧ trace18B (trace18F ψ a c) u ≤ trace18S (trace18F ψ a c) p := by
  let b := 1-p i
  have hb : b ∈ Ioo (0:ℝ) 1 := ⟨hi.1, by unfold b; linarith only [hi.2,hu.2]⟩
  obtain ⟨c,hc,hl,hr⟩ := trace18_split hs ha hb
  have hz : trace18F ψ a c 0 = 0 := by
    simp [trace18F, hs.zero, Real.zero_rpow (zero_lt_one.trans ha).ne']
  have hh := trace18_merge hp i hb.1 rfl hl.concaveOn hz
  refine ⟨c,hc,le_trans ?_ hh⟩
  rcases hi.2.eq_or_lt with he|he
  · exact le_of_eq (congrArg (trace18B (trace18F ψ a c)) he.symm)
  have h1 : b ∈ Icc b 1 := left_mem_Icc.mpr hb.2.le
  have h2 : 1-b ∈ Icc b 1 := by
    refine ⟨?_,sub_le_self _ hb.1.le⟩
    unfold b
    linarith only [he,hu.2]
  exact (quota18_strict hr h1 h2 (x := u) ⟨he,by unfold b; linarith only [he,hu.2]⟩).le

theorem trace18_power (hs : Trace18 ψ) (hp : Law p) (ha : 1 < a)
    (hu : u ∈ Ioo (0:ℝ) (1/2)) (he : trace18S ψ p ≤ trace18B ψ u) :
    u^a+(1-u)^a ≤ ∑ j, (p j)^a := by
  obtain ⟨i,hi⟩ := trace18_head hs hp hu he
  rcases hi.1.eq_or_lt with h|h
  · have hv : u ≤ 1 := by linarith only [hu.2]
    have hx : p i = 1 := by linarith only [h]
    have ht := add_le_add (Real.rpow_le_self_of_le_one hu.1.le hv ha.le)
      (Real.rpow_le_self_of_le_one (sub_nonneg.mpr hv) (sub_le_self _ hu.1.le) ha.le)
    refine ht.trans (le_trans ?_ (Finset.single_le_sum (f := fun j => (p j)^a)
      (fun j _ => Real.rpow_nonneg (hp.1 j) a) (Finset.mem_univ i)))
    change u + (1-u) ≤ p i ^ a
    rw [hx,Real.one_rpow]
    exact le_of_eq (by ring)
  obtain ⟨c,hc,hf⟩ := trace18_corrected hs hp ha hu i ⟨h,hi.2⟩
  unfold trace18S trace18B at he hf
  simp only [trace18F,Finset.sum_add_distrib,←Finset.mul_sum] at hf
  apply le_of_mul_le_mul_left _ hc
  linarith only [he,hf]

end Selection
