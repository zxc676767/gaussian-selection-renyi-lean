import StripFactor
import ZoneSchedule
import ZoneValue

/-! Transfer the analytic continuation of the weight on each panel
to all three translated integrands at all 384 sample nodes. -/
noncomputable section
open Set Real
namespace Selection

def LocalWeight (G : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ H : ℂ → ℂ,
    (∀ z, ringRect a b (7/2) z → DifferentiableAt ℂ H z ∧ ‖H z‖ ≤ Real.exp (2*z.im^2)) ∧
    ∀ t ∈ Icc a b, H t = G t

def PanelRange (a b : ℝ) : Prop :=
  ∀ z : ℂ, ringRect a b (7/2) z → |z.im| < 1.21 ∧ ∀ y : ℝ, |y| ≤ 3 → |z.re-y| ≤ 25

theorem zone_panel_exp {s : ℝ} (h : |s| < 1.21) : Real.exp (2*s^2) ≤ 100 := by
  have hs := sq_le_sq' (abs_le.mp h.le).1 (abs_le.mp h.le).2
  have he := pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 3) 3
  rw [← exp_nat_mul] at he
  exact (exp_le_exp.mpr (by push_cast;linarith only [hs])).trans (he.trans (by norm_num))

theorem StripFactor.panel {G f : ℝ → ℝ} {F : ℂ → ℂ} {a b y : ℝ}
    (hf : StripFactor f F) (hg : LocalWeight G a b) (hr : PanelRange a b) (hy : |y| ≤ 3) :
    RingExtension a b (7/2) (10^6) (fun t => G t * f (t-y)) := by
  obtain ⟨H,hh,he⟩ := hg
  refine ⟨fun z => H z * F (z-y),?_,?_⟩
  · intro z hz
    obtain ⟨hi,hx⟩ := hr z hz
    have hs : |(z-y).im| ≤ 1.26 := by
      rw [Complex.sub_im,Complex.ofReal_im,sub_zero]
      linarith
    have hs' : |(z-y).re| ≤ 25 := by
      rw [Complex.sub_re,Complex.ofReal_re]
      exact hx y hy
    obtain ⟨hd,hb⟩ := hh z hz
    refine ⟨hd.mul ((hf.diff _ hs).comp z (differentiableAt_id.sub_const (y:ℂ))),?_⟩
    rw [norm_mul]
    exact (mul_le_mul (hb.trans (zone_panel_exp hi)) (hf.localBound _ hs hs') (norm_nonneg _)
      (by norm_num)).trans (by norm_num)
  intro t ht
  simp only [he t ht,← Complex.ofReal_sub,hf.real,← Complex.ofReal_mul,Complex.ofReal_re]

theorem zone_pieces_of_weight {G : ℝ → ℝ}
    (hr : ∀ i < 55, PanelRange (zoneZ i) (zoneZ (i+1)))
    (hg : ∀ i < 55, LocalWeight G (zoneZ i) (zoneZ (i+1))) :
    ZonePieces G := by
  intro k _ i hi y f hf
  have hy : |y| ≤ 3 := zone_node_in k
  simp only [mem_insert_iff,mem_singleton_iff] at hf
  rcases hf with rfl|rfl|rfl
  · exact strip_f_factor.panel (hg i hi) (hr i hi) hy
  · exact strip_m_factor.panel (hg i hi) (hr i hi) hy
  exact strip_q_factor.panel (hg i hi) (hr i hi) hy

end Selection
