import Orbit11Cell

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {l : ℕ} {a b α h : ℝ}

/-- The entropy partition has one open band between successive
integer logarithms and a separate band at every interior anchor. -/
def Orbit11Sweep (l : ℕ) (a b : ℝ) : Prop :=
  ∃ j : ℕ, ∃ vertex : Bool, Orbit11Band (1+l+1) j vertex ∧
    0 < orbit11Cell l j vertex a b

theorem orbit11_sweep (hl : 0 < l) (ha : 1 < a) (hab : a ≤ b) :
    Orbit11Sweep l a b ↔ ∃ α ∈ Icc a b, ∃ h, Orbit11Competition l α h := by
  constructor
  · rintro ⟨j,vertex,B,ht⟩
    obtain ⟨x,_,y,_,hc⟩ := (orbit11_cell_iff B hl ha hab).mp ht
    exact ⟨_,orbit11_between hab x,_,hc⟩
  rintro ⟨α,⟨h₁,h₂⟩,h,hc⟩
  obtain ⟨j,vertex,B,y,hy,he⟩ := orbit11_band_cover hc.2.1
  obtain ⟨x,hx,hx'⟩ := orbit11_between_cover h₁ h₂
  exact ⟨j,vertex,B,(orbit11_cell_iff B hl ha hab).mpr ⟨x,hx,y,hy,by rwa [he,hx']⟩⟩

theorem orbit11_sweep_one (a b : ℝ) :
    Orbit11Sweep 1 a b ↔
      0 < orbit11Cell 1 1 false a b ∨
      0 < orbit11Cell 1 2 true a b ∨
      0 < orbit11Cell 1 2 false a b := by
  constructor
  · rintro ⟨j,vertex,⟨hj,hn,hv⟩,ht⟩
    cases vertex
    · rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
      · exact Or.inl ht
      exact Or.inr (Or.inr ht)
    have h := hv rfl
    have hj' : j = 2 := by omega
    subst j
    exact Or.inr (Or.inl ht)
  rintro (ht|ht|ht)
  · exact ⟨1,false,by norm_num [Orbit11Band],ht⟩
  · exact ⟨2,true,by norm_num [Orbit11Band],ht⟩
  exact ⟨2,false,by norm_num [Orbit11Band],ht⟩

theorem orbit11_middle_cells :
    (∃ α ∈ Icc (1.1:ℝ) 1.25, ∃ h, Orbit11Obstacle α h) ↔
      0 < orbit11Cell 1 1 false 1.1 1.25 ∨
      0 < orbit11Cell 1 2 true 1.1 1.25 ∨
      0 < orbit11Cell 1 2 false 1.1 1.25 := by
  rw [← orbit11_sweep_one,orbit11_sweep (by decide) (by norm_num) (by norm_num)]
  exact exists_congr (fun _ => and_congr_right (fun h => exists_congr (fun _ =>
    orbit11_obstacle_middle h.1 h.2)))

theorem orbit11_obstacle_range (ha : 1 < α) (ho : Orbit11Obstacle α h) :
    α ∈ Icc (1+1/70:ℝ) (1+7/17) ∧
      ∃ l : ℕ, 0 < l ∧ 1+l+1 ≤ 1+rankN 10 ∧ Orbit11Competition l α h := by
  obtain ⟨l,hn,hc⟩ := (orbit11_obstacle_iff ha).mp ho
  have he : ¬(α-1 ≤ 1/70 ∨ 7/17 ≤ α-1) := by
    intro e
    rw [curve10Limit,if_pos e] at hn
    omega
  have h₁ := lt_of_not_ge (fun h => he (Or.inl h))
  have h₂ := lt_of_not_ge (fun h => he (Or.inr h))
  exact ⟨⟨by linarith only [h₁],by linarith only [h₂]⟩,
    l,hc.1,hn.trans (curve10_ref_limit_bound _).2,hc⟩

theorem orbit11_all_cells :
    (∃ α > 1, ∃ h, Orbit11Obstacle α h) ↔
      ∃ l : ℕ, 0 < l ∧ 1+l+1 ≤ 1+rankN 10 ∧
        Orbit11Sweep l (1+1/70) (1+7/17) := by
  constructor
  · rintro ⟨α,ha,h,ho⟩
    obtain ⟨hr,l,hl,hn,hc⟩ := orbit11_obstacle_range ha ho
    exact ⟨l,hl,hn,(orbit11_sweep hl (by norm_num) (by norm_num)).mpr ⟨α,hr,h,hc⟩⟩
  rintro ⟨l,hl,_,hs⟩
  obtain ⟨α,hr,h,hc⟩ := (orbit11_sweep hl (by norm_num) (by norm_num)).mp hs
  have ha : 1 < α := (show (1:ℝ) < 1+1/70 by norm_num).trans_le hr.1
  exact ⟨α,ha,h,hc.obstacle ha⟩

end Selection
