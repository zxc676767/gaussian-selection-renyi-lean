import GridPanelBranch

/-! Closed-panel extension, with a bound depending only on the
imaginary part. -/
noncomputable section
open Set Complex
namespace Selection

theorem grid_panel_inside {i : ℕ} (hi : i < 55) {z : ℂ}
    (hz : ringRect (zoneZ i) (zoneZ (i+1)) (7/2) z) : z ∈ gridPanelDisk := by
  obtain ⟨him,hre⟩ := grid_panel_rect hi hz
  have hn : ‖z‖ ≤ |z.re| + |z.im| := by
    conv_lhs => rw [← re_add_im z]
    refine (norm_add_le _ _).trans ?_
    simp
  have h := hre 0 (by norm_num)
  rw [sub_zero] at h
  exact grid_panel_mem.mpr ⟨by linarith only [hn,h,him],him.le⟩

theorem grid_panel_norm {c p : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hp : 0 < p) (hp' : p ≤ 4) {a : ℝ} {w : ℂ}
    (hw : ‖exp w‖ ≤ Real.exp (a^2/2)) :
    ‖(c:ℂ)*exp ((p:ℂ)*w)‖ ≤ Real.exp (2*a^2) := by
  rw [norm_eq_abs,abs_exp,Real.exp_le_exp] at hw
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_pos hc,
    norm_eq_abs,abs_exp,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le hc').trans (Real.exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left hw hp.le,
    mul_le_mul_of_nonneg_right hp' (sq_nonneg a)]

theorem grid_panel_hol (Φ : ℂ → ℂ) (hd : Differentiable ℂ Φ)
    (hn : ∀ z : ℂ, |z.im| ≤ 1.21 → Φ z ≠ 0)
    (hb : ∀ z : ℂ, |z.im| ≤ 1.21 → ‖Φ z‖ ≤ Real.exp (z.im^2/2))
    (he : ∀ t : ℝ, Φ t = gaussianPhi t) {i : ℕ} (hi : i < 55) :
    ∃ H : ℂ → ℂ,
      (∀ z, ringRect (zoneZ i) (zoneZ (i+1)) (7/2) z →
        DifferentiableAt ℂ H z ∧ ‖H z‖ ≤ Real.exp (2*z.im^2)) ∧
      ∀ t ∈ Set.Icc (zoneZ i) (zoneZ (i+1)), H t = momentZoneG gridRate t := by
  obtain ⟨L,hL,hreal⟩ := grid_panel_log Φ hd hn he
  obtain ⟨c,p,hc,hc',hp,hp',hpower⟩ := grid_panel_power hi
  refine ⟨fun z => (c:ℂ)*exp ((p:ℂ)*L z),?_,?_⟩
  · intro z hz
    have h := grid_panel_inside hi hz
    obtain ⟨hdL,hΦ⟩ := hL z h
    refine ⟨by fun_prop,grid_panel_norm hc hc' hp hp' ?_⟩
    rw [hΦ]
    exact hb z h.2
  intro t ht
  dsimp only
  rw [hreal,hpower t ht,Real.rpow_def_of_pos (gaussianPhi_pos _),
    mul_comm (Real.log (gaussianPhi t)) p,ofReal_mul,ofReal_exp,ofReal_mul]

end Selection
