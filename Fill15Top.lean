import Fill15Upper

noncomputable section
open Set Real
namespace Selection

def fill15Detect (n : ℕ) (α h y : ℝ) : Prop :=
  ∃ r ∈ fill15UpperRows n h,
    0 < orbit11Length fun u => y < orbit11Encoded true r.1 r.2 (n-(r.1+r.2)) α h u

def fill15Upper (n : ℕ) (α h : ℝ) :=
  orbit11Decode (orbit11Length (fill15Detect n α h))

variable {n : ℕ} [NeZero n] {α h y : ℝ} {p : Fin n → ℝ}

theorem fill15_detect (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    fill15Detect n α h y ↔ y < orbit11Encode (orbit11Answer true n α h) := by
  constructor
  · rintro ⟨⟨k,l⟩,hr,hd⟩
    have S := ((fill15_slots hh.2).mpr ⟨hr,rfl⟩).1
    have hc : ContinuousOn (orbit11Encoded true k l (n-(k+l)) α h) (Ioo 0 1) :=
      orbit11_encode_cont.comp_continuousOn (S.continuous ha)
    obtain ⟨u,hu,hlt⟩ := (orbit11_length_gt hc y).mp hd
    obtain ⟨hp,he,hw⟩ := S.feasible ha hu
    exact hlt.trans_le (orbit11_encode_strict.monotone (hw.symm.trans_le (orbit11_max_bound ha hp he)))
  intro ht
  obtain ⟨q,hq⟩ := orbit11_max_achieved ha (show h ∈ Icc 0 (log n) from ⟨hh.1.le,hh.2.le⟩)
  obtain ⟨k,l,hr,_,u,hu,hw,_⟩ := (fill15_upper_cover ha hh).mp hq
  have S := ((fill15_slots hh.2).mpr ⟨hr,rfl⟩).1
  have hc : ContinuousOn (orbit11Encoded true k l (n-(k+l)) α h) (Ioo 0 1) :=
    orbit11_encode_cont.comp_continuousOn (S.continuous ha)
  rw [←hw] at ht
  exact ⟨(k,l),hr,(orbit11_length_gt hc y).mpr ⟨u,hu,ht⟩⟩

theorem fill15_upper_value (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    fill15Upper n α h = orbit11Answer true n α h := by
  have he : orbit11Length (fill15Detect n α h) = orbit11Encode (orbit11Answer true n α h) :=
    orbit11_length_cut (orbit11_encode _) (fun _ _ => fill15_detect ha hh)
  rw [fill15Upper,he,orbit11_decode]

theorem fill15_upper (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    Orbit11Opt true α h p ↔
      ∃ k l, (k,l) ∈ fill15UpperRows n h ∧ ∃ H : k+l+(n-(k+l)) ≤ n,
        ∃ u ∈ Ioo (0:ℝ) 1, orbit11Track k l (n-(k+l)) α h u = fill15Upper n α h ∧
          ∃ σ : Equiv.Perm (Fin n), p = orbit11Point α h u H ∘ σ := by
  rw [fill15_upper_value ha hh]
  exact fill15_upper_cover ha hh

end Selection