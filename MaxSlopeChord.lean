import ScoreHigher
import MillsBarrier
import GaussianLevels

/-! Lower semicontinuity of the secant slopes needed for an exchange.
The single fixed comparison point on the left is chosen strictly below
the common price. This avoids differentiating a moving calibration. -/
noncomputable section
open scoped Topology
open Real Filter Set MeasureTheory
namespace Selection

variable {n : ℕ} {p c v : Fin n → ℝ} {α h : ℝ} {i j : Fin n}

theorem max_slope_shift (hp : Law p) {a b : ℝ} (hv : ∀ l, c l-v l < b-a) :
    gaussianJ p v a ≤ gaussianJ p c b := by
  rw [gaussianJ_shifted,gaussianJ_shifted]
  apply integral_mono (shiftedScore_integrable hp v a) (shiftedScore_integrable hp c b)
  intro t
  unfold shiftedScore gaussianK
  apply mul_le_mul_of_nonneg_right _ (gaussianOmega_pos _).le
  refine Finset.prod_le_prod (fun _ _ => (gaussianPhi_pos _).le) ?_
  intro l _
  exact gaussianPhi_strict.monotone (by linarith only [hv l])

theorem max_slope_chord (hp : Law p) (v : Fin n → ℝ) {a x y L : ℝ}
    (hax : a < x) (hxy : x < y)
    (h : gaussianJ p v a-L*a < gaussianJ p v x-L*x) :
    L*(y-x) < gaussianJ p v y - gaussianJ p v x := by
  have hc : ConvexOn ℝ univ (gaussianJ p v) :=
    (strictConvexOn_of_deriv2_pos convex_univ
      (fun t _ => (gaussianJ_differentiable hp v t).continuousAt.continuousWithinAt)
      (fun t _ => gaussianJ_second_pos hp v t)).convexOn
  have hw := hc.slope_mono_adjacent (mem_univ a) (mem_univ y) hax hxy
  exact (lt_div_iff₀ (sub_pos.mpr hxy)).mp
    ((show L < (gaussianJ p v x-gaussianJ p v a)/(x-a) by
      rw [lt_div_iff₀ (sub_pos.mpr hax)]
      linarith only [h]).trans_le hw)

theorem max_slope_left (hp : Law p) (c : Fin n → ℝ) {x L : ℝ}
    (hl : L < deriv (gaussianJ p c) x) :
    ∃ a b : ℝ, a < x ∧ a < b ∧ gaussianJ p c b - L*a < gaussianJ p c x - L*x := by
  have hD := (gaussianJ_differentiable hp c x).hasDerivAt.sub ((hasDerivAt_id' x).const_mul L)
  obtain ⟨a,ha,h⟩ := left_decrease_witness hD (by simpa using sub_pos.mpr hl)
    (show x-1 < x by linarith)
  have hx : a < x := lt_of_le_of_ne ha.2 (fun e => by subst a; exact (lt_irrefl _ h))
  have ht : Tendsto (fun t => gaussianJ p c t-L*a) (𝓝[>] a) (𝓝 (gaussianJ p c a-L*a)) :=
    ((gaussianJ_differentiable hp c a).continuousAt.sub continuousAt_const).continuousWithinAt
  obtain ⟨b,hb,hba⟩ := ((ht.eventually (gt_mem_nhds h)).and self_mem_nhdsWithin).exists
  exact ⟨a,b,hx,hba,hb⟩

theorem max_slope_lower (hs : PriceSolution α h p c) (hj : 0 < p j)
    {L : ℝ} (hl : L < deriv (gaussianJ p c) (c j)) :
    ∀ᶠ z : (Fin n → ℝ) × (Fin n → ℝ) in 𝓝 (p,c),
      (∀ l, z.1 l = gaussianJ p z.2 (z.2 l)) → z.1 j < z.1 i →
        z.2 j < z.2 i ∧ L*(z.2 i-z.2 j) < z.1 i-z.1 j := by
  obtain ⟨a,b,hax,hab,he⟩ := max_slope_left hs.law c hl
  rw [← hs.mass j hj] at he
  let F := 𝓝 (p,c)
  have hu (l : Fin n) : Tendsto (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.1 l) F (𝓝 (p l)) :=
    ((continuous_apply l).comp continuous_fst).continuousAt
  have hv (l : Fin n) : Tendsto (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.2 l) F (𝓝 (c l)) :=
    ((continuous_apply l).comp continuous_snd).continuousAt
  have hbound : ∀ᶠ z : (Fin n → ℝ) × (Fin n → ℝ) in F, ∀ l, c l-z.2 l < b-a := by
    apply Filter.eventually_all.mpr
    intro l
    exact (tendsto_const_nhds.sub (hv l)).eventually
      (gt_mem_nhds (show c l-c l < b-a by linarith only [hab]))
  have hw := (hu j).sub ((hv j).const_mul L)
  filter_upwards [hbound,(hv j).eventually (lt_mem_nhds hax),hw.eventually (lt_mem_nhds he)]
    with z hz hzj hz'
  intro hm hji
  have hji' : z.2 j < z.2 i := by
    apply (gaussianJ_strictMono hs.law z.2).lt_iff_lt.mp
    rwa [← hm,← hm]
  refine ⟨hji',?_⟩
  rw [hm i,hm j]
  apply max_slope_chord hs.law _ hzj hji'
  rw [← hm]
  exact (sub_le_sub (max_slope_shift hs.law hz) le_rfl).trans_lt hz'

end Selection
