import Slide10Move
import Slide10Raw

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {x k d s K : ℝ} {p : ℝ → ℝ}

theorem slide10_match (h : Cap10Law x p)
    (hp : ∀ t, cap10Free p t → log (p t) = k*osc9Z x t+d)
    (hk : 0 ≤ k) (hs : 0 ≤ s) {A : ℝ} (ha : 0 < A) (K : ℝ) (g : ℝ → ℝ) :
    cap10Int (x+s) (slide10P p (x+s) k (d-log A) (s*K)) g =
      slide10Raw (osc9Measure x p) x (k+1) K g s / A := by
  rw [slide10Raw,cap10_convert x h.mono h.nn,cap10Int,cap10Int,← integral_div]
  apply integral_congr_ae
  filter_upwards [slide10_move hp h.mono h.nn hk hs ha K] with t ht
  rw [ht]
  ring

theorem slide10_compare (h : Cap10Law x p)
    (hp : ∀ t, cap10Free p t → log (p t) = k*osc9Z x t+d)
    (hb : ∀ y q, Cap10Law y q → cap10D y q ≤ cap10D x p)
    (hk : 0 ≤ k) (hs : 0 ≤ s) (hK : 0 ≤ K) (hl : s*K ≤ k)
    (ha : 0 < slide10Raw (osc9Measure x p) x (k+1) K (fun _ => 1) s)
    (hM : slide10Moment (osc9Measure x p) x (k+1) K millsL s ≤ 5) :
    osc9D (slide10Moment (osc9Measure x p) x (k+1) K millsL s)
      (slide10Moment (osc9Measure x p) x (k+1) K millsQ s)
      (slide10Moment (osc9Measure x p) x (k+1) K wr9R s) ≤ cap10D x p := by
  let A := slide10Raw (osc9Measure x p) x (k+1) K (fun _ => 1) s
  let q := slide10P p (x+s) k (d-log A) (s*K)
  obtain ⟨hm,hn,hc⟩ := slide10_form p (x+s) k (d-log A) (mul_nonneg hs hK) hl
  have he (g : ℝ → ℝ) : cap10Int (x+s) q g =
      slide10Moment (osc9Measure x p) x (k+1) K g s := slide10_match h hp hk hs ha K g
  have hv : (∫ t, osc9Density (x+s) q t) = 1 := by
    have hi := he (fun _ => 1)
    simp only [cap10Int,mul_one,slide10Moment] at hi
    exact hi.trans (div_self ha.ne')
  rw [← he] at hM
  rw [← he,← he,← he]
  exact hb _ _ ⟨add_nonneg h.offset hs,hm,hn,hc,hv,hM⟩

end Selection
