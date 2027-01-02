import Run18WinningCost
import Run18WinningScale

/-! Exact quadratic decay, including arbitrary bounded shifts with a limit. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem winning18_cost_limit {k : ℝ} (hk : 0 < k) (m : ℕ) :
    Tendsto (fun x => winning18Cost k m x / x^2) atTop (𝓝 (winning18C k)) := by
  have h1 := winning18_scale (by positivity : 0 < k/(k+1))
  have h2 := (winning18_scale (by positivity : 0 < (1:ℝ)/(k+1))).const_mul k
  have h3 := (tendsto_const_nhds (x := (m-1:ℕ)*shannon18L 0)).div_atTop shannon18_square
  have h := (h1.add h2).add h3
  have he : (k/(k+1))^2/2 + k*((1/(k+1))^2/2) + 0 = winning18C k := by
    unfold winning18C
    field_simp
    ring
  rw [he] at h
  refine h.congr (fun x => ?_)
  rw [winning18Cost,add_div,add_div,mul_div_assoc k]

theorem winning18_limit {ι : Type*} {F : Filter ι} {x d : ι → ℝ} {v : ℝ}
    (j m : ℕ) (hx : Tendsto x F atTop) (hd : Tendsto d F (𝓝 v))
    (hp : ∀ᶠ i in F, 0 ≤ d i) :
    Tendsto (fun i => -log (winning18V j m (d i) (x i))/(x i)^2)
      F (𝓝 (winning18C ((j:ℝ)+1))) := by
  have hl := (winning18_quotient hx hd).const_mul (winning18C ((j:ℝ)+1))
  rw [mul_one] at hl
  have hu := (winning18_cost_limit (by positivity : (0:ℝ) < (j:ℝ)+1) m).comp hx
  have he : ∀ᶠ i in F, d i ≤ x i := by
    filter_upwards [hx.eventually (eventually_ge_atTop (v+1)),
      hd.eventually (gt_mem_nhds (lt_add_one v))] with i ha hb
    exact le_trans (le_of_lt hb) ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [he,hp] with i ha hb
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (winning18_bounds j m hb ha).1 (sq_nonneg _)
  filter_upwards [he,hp] with i ha hb
  exact div_le_div_of_nonneg_right (winning18_bounds j m hb ha).2 (sq_nonneg _)

end Selection
