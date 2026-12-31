import Orbit11Arc

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h : ℝ}

theorem orbit11_angular_scores (hk : 0 < k) (hm : 0 < m) (ha : 1 < α)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    ContinuousOn (fun u => orbit11A k l m u (orbit11Radius k l m α h u)) (Ioo 0 1) ∧
    ContinuousOn (fun u => orbit11B k l m u (orbit11Radius k l m α h u)) (Ioo 0 1) ∧
    ContinuousOn (fun u => orbit11C k l m u (orbit11Radius k l m α h u)) (Ioo 0 1) := by
  apply orbit11_scores_on hk l m (orbit11_radius_on hk hm ha lo hi)
  intro u hu
  have H : Orbit11Shape k l m u := ⟨hk,hm,hu.1,hu.2⟩
  exact (H.scale ha lo hi).1.le

theorem orbit11_law_cont (hk : 0 < k) (hm : 0 < m) (ha : 1 < α)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hn : k+l+m ≤ n) :
    ContinuousOn (fun u => orbit11Law α h u hn) (Ioo 0 1) := by
  obtain ⟨h₁,h₂,h₃⟩ := orbit11_angular_scores hk hm ha lo hi
  apply continuousOn_pi.mpr
  intro i
  simp only [orbit11Law,Orbit11Block.ray,Orbit11Block.canon_eval]
  by_cases e : i.val < k
  · simp only [e,if_true]
    exact h₁
  simp only [e,if_false]
  by_cases e' : i.val < k+l
  · simp only [e',if_true]
    exact h₂
  simp only [e',if_false]
  by_cases e'' : i.val < k+l+m
  · simp only [e'',if_true]
    exact h₃
  simp only [e'',if_false]
  exact continuousOn_const

theorem orbit11_residual_cont (hk : 0 < k) (hm : 0 < m) (ha : 1 < α)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    ContinuousOn (orbit11Residual k l m α h) (Ioo 0 1) := by
  obtain ⟨h₁,h₂,h₃⟩ := orbit11_angular_scores hk hm ha lo hi
  have hc : Continuous (fun t : ℝ => t^(α-1)) :=
    continuous_id.rpow_const (fun _ => Or.inr (sub_nonneg.mpr ha.le))
  exact ((hc.comp_continuousOn h₁).sub (hc.comp_continuousOn h₂)).sub
    (continuousOn_id.mul ((hc.comp_continuousOn h₁).sub (hc.comp_continuousOn h₃)))

theorem orbit11_width_cont (hk : 0 < k) (hm : 0 < m) (ha : 1 < α)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    ContinuousOn (orbit11Width k l m α h) (Ioo 0 1) := by
  let hn := le_refl (k+l+m)
  letI : NeZero (k+l+m) := ⟨by omega⟩
  have H (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : Orbit11Shape k l m u := ⟨hk,hm,hu.1,hu.2⟩
  have A (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) := orbit11_arc_feasible (H u hu) ha lo hi hn
  have hw := (gaussianWidth_continuous _).comp (orbit11_law_cont hk hm ha lo hi hn)
    (fun u hu => (A u hu).1)
  exact hw.congr (fun u hu => (A u hu).2.2.symm)

end Selection
