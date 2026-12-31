import Orbit11Benchmark

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n l : ℕ} {α h : ℝ}

def Orbit11Obstacle (α h : ℝ) : Prop :=
  ∃ d : ℕ, ∃ hd : NeZero d, @Orbit11Exception d hd α h

def Orbit11Competition (l : ℕ) (α h : ℝ) : Prop :=
  0 < l ∧ h ∈ Ioo 0 (log (↑(1+l+1 : ℕ))) ∧
    ∃ u ∈ Ioo (0:ℝ) 1, Orbit11Benchmark (1+l+1) α h (orbit11Track 1 l 1 α h u)

theorem orbit11_middle_strip (l : ℕ) :
    Orbit11Strip false (1+l+1) 1 l 1 h ↔ h ∈ Ioo 0 (log (↑(1+l+1 : ℕ))) := by
  simp [Orbit11Strip,Orbit11Row]

theorem Orbit11Competition.obstacle (hc : Orbit11Competition l α h)
    (ha : 1 < α) : Orbit11Obstacle α h := by
  obtain ⟨hl,hh,u,hu,hb⟩ := hc
  exact ⟨1+l+1,inferInstance,((orbit11_middle_strip l).mpr hh).exception ha hl hu hb⟩

theorem orbit11_row_competes [NeZero n] (ha : 1 < α) (hl : 0 < l) (hn : 1+l+1 ≤ n)
    (hr : ∃ p : Fin n → ℝ, Orbit11Opt false α h p ∧ Orbit11Pattern p 1 l 1) :
    Orbit11Competition l α h := by
  obtain ⟨S,hb⟩ := orbit11_row_benchmark ha (orbit11_min_row_transfer ha le_rfl hn hr)
  exact ⟨hl,(orbit11_middle_strip l).mp S,hb⟩

theorem orbit11_cap [NeZero n] (ha : 1 < α) (hl : 0 < l)
    (hr : ∃ p : Fin n → ℝ, Orbit11Opt false α h p ∧ Orbit11Pattern p 1 l 1) :
    1+l+1 ≤ curve10Limit (α-1) := by
  obtain ⟨p,⟨hp,he,hm⟩,hpat⟩ := hr
  have hl' : IsLocalMinOn gaussianWidth (full10Face α h p) p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  rw [← hpat.size]
  apply le_of_not_gt
  intro e
  have hc := (gaussian_curve10_ref_window ha hp he (Or.inl e) hl').1
  rw [hpat.three hl] at hc
  omega

theorem orbit11_obstacle_iff (ha : 1 < α) :
    Orbit11Obstacle α h ↔
      ∃ l : ℕ, 1+l+1 ≤ curve10Limit (α-1) ∧ Orbit11Competition l α h := by
  constructor
  · rintro ⟨d,hd,hx⟩
    letI := hd
    obtain ⟨l,hl,hn,hr⟩ := (orbit11_exception_iff ha).mp hx
    exact ⟨l,orbit11_cap ha hl hr,orbit11_row_competes ha hl hn hr⟩
  rintro ⟨_,_,hc⟩
  exact hc.obstacle ha

theorem orbit11_obstacle_middle (hl : 1.1 ≤ α) (hu : α ≤ 1.25) :
    Orbit11Obstacle α h ↔ Orbit11Competition 1 α h := by
  have ha : 1 < α := by linarith only [hl]
  constructor
  · rintro ⟨d,hd,hx⟩
    letI := hd
    obtain ⟨hn,_,_,hr⟩ := orbit11_middle_exception hl hu hx
    exact orbit11_row_competes ha (by decide) hn hr
  exact fun hc => hc.obstacle ha

end Selection
