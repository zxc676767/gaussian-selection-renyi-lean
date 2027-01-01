import Seed18Near

/-! Balancing a linear or quadratic price gain against the entropy of
an exponentially small atom. No distinction between tied and untied
active prices is needed. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace Selection

variable {C M y D u d : ℝ}

theorem grow18_choose (hC : 1 ≤ C) (hD : 0 ≤ D) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ u in atTop, ∃ d ∈ Ioo (0:ℝ) b, 2*C*(D*d+d^2) = u*exp (-u) := by
  have h : Tendsto (fun u : ℝ => u*exp (-u)) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hC' : 0 < C := by linarith only [hC]
  have hp : 0 < 2*C*(D*b+b^2) := by positivity
  filter_upwards [h.eventually (gt_mem_nhds hp),eventually_gt_atTop 0] with u hu hu'
  have hl : 0 < u*exp (-u) := mul_pos hu' (exp_pos _)
  let f := fun d : ℝ => 2*C*(D*d+d^2)
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 < u*exp (-u) := by simpa [f] using hl
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc hb.le hf.continuousOn
    (show u*exp (-u) ∈ Icc (f 0) (f b) from ⟨h₀.le,le_of_lt hu⟩)
  exact ⟨d,⟨hd.1.lt_of_ne (fun ht => h₀.ne ((congrArg f ht).trans he)),
    hd.2.lt_of_ne (fun ht => (show u*exp (-u) < f b from hu).ne
      (he.symm.trans (congrArg f ht)))⟩,he⟩

theorem grow18_trade (hC : 1 ≤ C) (hM : 1 ≤ M) (hD : 0 ≤ D)
    (hd : 0 < d) (h : 2*C*(D*d+d^2) = u*exp (-u)) (hu : 2*C < u)
    {A : ℝ} (hA : A < u/(16*M*C)) :
    C*(D*d+d^2+exp (-u)) < u*exp (-u) ∧
    exp (-u)*(A+u/(16*M*C)) < D*d + d^2/(4*M) := by
  have hC' : 0 < C := by linarith only [hC]
  have hM' : 0 < M := by linarith only [hM]
  constructor
  · linarith only [h,mul_lt_mul_of_pos_right hu (exp_pos (-u))]
  calc
    _ < exp (-u)*(u/(16*M*C)+u/(16*M*C)) :=
      mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hA le_rfl) (exp_pos _)
    _ = (D*d+d^2)/(4*M) := by
      field_simp
      linarith only [congrArg (fun z => z * M) h]
    _ ≤ _ := by
      rw [add_div]
      apply add_le_add _ le_rfl
      rw [div_le_iff₀ (by positivity)]
      exact le_mul_of_one_le_right (by positivity) (by linarith only [hM])

theorem grow18_balance (hC : 1 ≤ C) (hM : 1 ≤ M) (hD : 0 ≤ D) (hy : 0 < y)
    {P : ℝ → Prop} (hP : ∀ᶠ t in 𝓝[>] (0:ℝ), P t) (A : ℝ) :
    ∃ u d : ℝ, 0 < d ∧ exp (-u) ≤ 1 ∧ d+exp (-u) < y ∧ P (d/(2*M)) ∧
      C*(D*d+d^2+exp (-u)) < u*exp (-u) ∧
      exp (-u)*(A+u/(16*M*C)) < D*d + d^2/(4*M) := by
  obtain ⟨b,hb,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hP
  have hC' : 0 < C := by linarith only [hC]
  have hM' : 0 < M := by linarith only [hM]
  have hv : 0 < 16*M*C := by positivity
  have hb' : 0 < b := hb
  have hδ : 0 < min (y/2) (b*(2*M)) := lt_min (by positivity) (by positivity)
  have hf := (grow18_choose hC hD hδ).and
    ((eventually_gt_atTop (2*C)).and ((eventually_gt_atTop (A*(16*M*C))).and
      (tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds (show 0 < y/2 by positivity)))))
  obtain ⟨u,⟨d,⟨hd,hb''⟩,he⟩,hu,hA,hs⟩ := hf.exists
  obtain ⟨hy',ht⟩ := lt_min_iff.mp hb''
  change exp (-u) < y/2 at hs
  exact ⟨u,d,hd,exp_le_one_iff.mpr (by linarith only [hu,hC]),by linarith only [hy',hs],
    hsub ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr ht⟩,
    grow18_trade hC hM hD hd he hu ((lt_div_iff₀ hv).mpr hA)⟩

end Selection
