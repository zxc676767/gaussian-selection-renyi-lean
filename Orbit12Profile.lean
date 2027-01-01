import Orbit12Dual

/-! The two scalar inverses, retaining all equality cases at both ends. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {α w h x y : ℝ} {upper : Bool} {p : Fin n → ℝ}

/-- The upper width profile corresponds to a lower entropy at fixed
width. The lower width profile corresponds to an upper entropy. -/
def Orbit12Winner (upper : Bool) (α w : ℝ) (p : Fin n → ℝ) :=
  Law p ∧ gaussianWidth p = w ∧ if upper then
    IsMinOn (entropy α) {q | Law q ∧ gaussianWidth q = w} p
  else IsMaxOn (entropy α) {q | Law q ∧ gaussianWidth q = w} p

theorem orbit12_dual (ha : 1 < α) :
    Orbit12Winner upper α w p ↔
      gaussianWidth p = w ∧ Orbit11Opt upper α (entropy α p) p := by
  by_cases he : gaussianWidth p = w
  · subst w
    by_cases hp : Law p
    · cases upper <;>
        simp only [Orbit12Winner,Orbit11Opt,hp,Bool.false_eq_true,if_false,if_true,
          true_and,orbit12_lower_iff ha hp,orbit12_upper_iff ha hp]
    simp [Orbit12Winner,Orbit11Opt,hp]
  simp [Orbit12Winner,he]

theorem Orbit11Opt.width12 (ho : Orbit11Opt upper α h p) (ha : 1 < α) :
    orbit11Answer upper n α h = gaussianWidth p := by
  cases upper
  · exact orbit11_min_answer ha ho.1 ho.2.1 ho.2.2
  exact orbit11_max_answer ha ho.1 ho.2.1 ho.2.2

theorem orbit12_achieved (upper : Bool) (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    ∃ p : Fin n → ℝ, Orbit11Opt upper α h p := by
  cases upper
  · exact orbit11_min_achieved ha hh
  exact orbit11_max_achieved ha hh

theorem orbit12_order (n : ℕ) [NeZero n] (upper : Bool) (ha : 1 < α) :
    StrictMonoOn (orbit11Answer upper n α) (Icc 0 (log n)) := by
  intro x hx y hy hxy
  obtain ⟨p,hp⟩ := orbit12_achieved upper ha hx
  obtain ⟨q,hq⟩ := orbit12_achieved upper ha hy
  rw [hp.width12 ha,hq.width12 ha]
  have he := hp.2.1.trans_lt (hxy.trans_eq hq.2.1.symm)
  cases upper
  · exact gaussian_min_strict ha hp.1 hq.1 he (by rw [hp.2.1];exact hp.2.2)
  exact gaussian_max_strict ha hp.1 hq.1 he (by rw [hq.2.1];exact hq.2.2)

def orbit12Top (n : ℕ) [NeZero n] := gaussianWidth (nearUniform n)

theorem orbit12_top_uniform (n : ℕ) [NeZero n] : orbit12Top n = orbit11UniformWidth n := by
  have ht := (orbit11_uniform_iff (n := n) (p := orbit11Uniform n n)
    (h := log n) (by norm_num : (1:ℝ) < 2) (NeZero.pos n)).mpr ⟨le_rfl,rfl,rfl⟩
  have he := (entropy_eq_log_iff ht.1.1 (by norm_num : (1:ℝ) < 2)).mp ht.1.2.1
  have hu : orbit11Uniform n n = nearUniform n := by
    funext i
    simpa only [nearUniform,one_div] using he i
  rw [orbit12Top,←hu]
  exact orbit11_uniform_width (by norm_num : (1:ℝ) < 2) ht.1 (NeZero.pos n) ht.2

theorem orbit12_top (hp : Law p) :
    gaussianWidth p ∈ Icc 0 (orbit12Top n) := ⟨orbit12_nonneg hp,stable11_cap hp⟩

theorem orbit12_width_feasible (ha : 1 < α) (hw : w ∈ Icc 0 (orbit12Top n)) :
    ∃ p : Fin n → ℝ, Law p ∧ gaussianWidth p = w := by
  have hh : (0:ℝ) ∈ Icc 0 (log n) :=
    ⟨le_rfl,log_nonneg (by exact_mod_cast NeZero.pos n)⟩
  obtain ⟨p,hp,he,_⟩ := orbit11_min_achieved ha hh
  have h0 := orbit12_vertex hp ((entropy_eq_zero_iff hp ha).mp he)
  have hc : IsPreconnected {p : Fin n → ℝ | Law p} := (convex_stdSimplex ℝ (Fin n)).isPreconnected
  exact hc.intermediate_value (a := p) (b := nearUniform n) hp (nearUniform_law (NeZero.pos n))
    (gaussianWidth_continuous n) ⟨h0.trans_le hw.1,hw.2⟩

theorem orbit12_attained (upper : Bool) (ha : 1 < α) (hw : w ∈ Icc 0 (orbit12Top n)) :
    ∃ p : Fin n → ℝ, Orbit12Winner upper α w p := by
  have hs : IsCompact {q : Fin n → ℝ | Law q} := isCompact_stdSimplex (Fin n)
  have ht : IsCompact {q : Fin n → ℝ | Law q ∧ gaussianWidth q = w} :=
    hs.of_isClosed_subset
      (hs.isClosed.isClosed_eq (gaussianWidth_continuous n) (continuousOn_const (c := w)))
      (fun _ h => h.1)
  obtain ⟨q,hq,he⟩ := orbit12_width_feasible ha hw
  have he' : {p : Fin n → ℝ | Law p ∧ gaussianWidth p = w}.Nonempty := ⟨q,hq,he⟩
  have hc : ContinuousOn (entropy α) {p : Fin n → ℝ | Law p ∧ gaussianWidth p = w} :=
    (entropy_continuousOn n ha).mono fun _ h => h.1
  cases upper
  · obtain ⟨p,⟨hp,hv⟩,hm⟩ := ht.exists_isMaxOn he' hc
    exact ⟨p,hp,hv,hm⟩
  obtain ⟨p,⟨hp,hv⟩,hm⟩ := ht.exists_isMinOn he' hc
  exact ⟨p,hp,hv,hm⟩

end Selection
