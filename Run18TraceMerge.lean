import Run18TraceBase

/-! The chord through zero bounds every summand below.
All entries in the sum may be zero, except when the total mass is fixed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p : Fin n → ℝ} {b : ℝ} {f : ℝ → ℝ}

theorem trace18_chord (hb : 0 < b) (hf : ConcaveOn ℝ (Icc 0 b) f)
    (hz : f 0 = 0) {x : ℝ} (hx : x ∈ Icc 0 b) :
    (x/b)*f b ≤ f x := by
  have he := hf.2 (right_mem_Icc.mpr hb.le) (left_mem_Icc.mpr hb.le)
    (div_nonneg hx.1 hb.le) (sub_nonneg.mpr ((div_le_one hb).mpr hx.2)) (by ring : x/b+(1-x/b)=1)
  simpa only [smul_eq_mul, hz, mul_zero, add_zero, div_mul_cancel₀ x hb.ne'] using he

theorem trace18_sum (hb : 0 < b) (hf : ConcaveOn ℝ (Icc 0 b) f)
    (hz : f 0 = 0) (hp : Law p) (s : Finset (Fin n)) (hc : ∀ i ∈ s, p i ≤ b) :
    ((∑ i ∈ s, p i)/b)*f b ≤ ∑ i ∈ s, f (p i) := by
  rw [Finset.sum_div,Finset.sum_mul]
  exact Finset.sum_le_sum (fun i hi => trace18_chord hb hf hz ⟨hp.1 i,hc i hi⟩)

theorem trace18_merge (hp : Law p) (i : Fin n) (hb : 0 < b) (h : 1-p i = b)
    (hf : ConcaveOn ℝ (Icc 0 b) f) (hz : f 0 = 0) :
    trace18B f b ≤ trace18S f p := by
  have he : ∑ k ∈ Finset.univ.erase i, p k = b := by
    rw [← h,eq_sub_iff_add_eq,Finset.sum_erase_add _ _ (Finset.mem_univ i),hp.2]
  have hl := trace18_sum hb hf hz hp (Finset.univ.erase i)
    (fun k hk => (Finset.single_le_sum (f := p) (fun j _ => hp.1 j) hk).trans_eq he)
  rw [he,div_self hb.ne',one_mul] at hl
  unfold trace18B trace18S
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), show 1-b = p i by linarith only [h]]
  exact add_le_add hl le_rfl

end Selection
