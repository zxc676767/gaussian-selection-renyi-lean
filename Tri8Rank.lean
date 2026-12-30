import FisherHull

/-! Rank-sensitive curvature estimates for arbitrary finite products.
The score derivative is bounded using every factor whose offset is
below the observation point, including ties. -/
noncomputable section
open Real MeasureTheory Set
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {a x K : ℝ} {L : Finset (Fin n)}

theorem tri8_many (hl : L ⊆ positiveSupport p) (hx : ∀ i ∈ L, v i ≤ x)
    {u : ℝ} (hu : x ≤ u) (z : ℝ) :
    (L.card:ℝ)*millsV (z-u) ≤ offsetSumV p v z := by
  have hV : StrictMono millsV := strictMono_of_deriv_pos fun t => by
    rw [(millsV_deriv t).deriv]
    exact mul_pos (gaussianOmega_pos _) (millsQ_pos _)
  calc
    (L.card:ℝ)*millsV (z-u) = ∑ _i ∈ L, millsV (z-u) := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ L, millsV (z-v i) := Finset.sum_le_sum
      (fun i hi => hV.monotone (sub_le_sub_left ((hx i hi).trans hu) z))
    _ ≤ offsetSumV p v z := Finset.sum_le_sum_of_subset_of_nonneg hl
      (fun _ _ _ => (millsV_pos _).le)

theorem tri8_rank_algebra {V W N r : ℝ} (hV0 : 0 ≤ V) (hV : V ≤ 1)
    (hW : r*V ≤ W) (h1 : N*a^2 ≤ K) (h2 : (N-r)*a^2+(1-a)^2 ≤ K) :
    0 ≤ K + a*((W-N)*a) + (1-a)*(V*(a-1)) := by
  linarith only [mul_le_mul_of_nonneg_right hW (sq_nonneg a),
    mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hV),
    mul_le_mul_of_nonneg_right h2 hV0]

def tri8Kernel (p v : Fin n → ℝ) (a K x m t u : ℝ) :=
  exp ((K+a-1)*(u-x)^2/2) * fisherKernel p v a x m t u

def tri8Score (p v : Fin n → ℝ) (a K x m t u : ℝ) :=
  fisherScore p v a x m t u + (K+a-1)*(u-x)

theorem tri8_rank_kernel (p v : Fin n → ℝ) (a K x m t u : ℝ) :
    HasDerivAt (tri8Kernel p v a K x m t)
      (tri8Kernel p v a K x m t u * tri8Score p v a K x m t u) u := by
  have hd : HasDerivAt (fun z => (K+a-1)*(z-x)^2/2) ((K+a-1)*(u-x)) u := by
    convert ((((hasDerivAt_id' u).sub_const x).pow 2).const_mul (K+a-1)).div_const 2 using 1
    ring
  convert hd.exp.mul (fisher_kernel_deriv p v a x m t u) using 1
  unfold tri8Kernel tri8Score
  ring

theorem tri8_rank_deriv (hl : L ⊆ positiveSupport p) (hx : ∀ i ∈ L, v i ≤ x)
    (h1 : ((positiveSupport p).card:ℝ)*a^2 ≤ K)
    (h2 : (((positiveSupport p).card:ℝ)-(L.card:ℝ))*a^2+(1-a)^2 ≤ K)
    (m t u : ℝ) (hu : x ≤ u) :
    ∃ w, 0 ≤ w ∧ HasDerivAt (tri8Score p v a K x m t) w u := by
  have hd := (hasDerivAt_id' u).sub_const x
  have hz := (hd.const_mul a).const_add t
  have hs := ((((hd.const_mul (1-a)).sub_const m).add
    (((fisher_sum_deriv p v (t+a*(u-x))).comp u hz).const_mul a)).add
    (((millsL_deriv _).comp u (hz.sub (hasDerivAt_id' u))).const_mul (1-a))).add
    (hd.const_mul (K+a-1))
  simp only [mul_one,Function.comp_def] at hs
  refine ⟨_,?_,hs⟩
  linarith only [tri8_rank_algebra (millsV_pos _).le (millsV_lt_one _).le
    (tri8_many hl hx hu (t+a*(u-x))) h1 h2]

theorem tri8_rank_integral (p v : Fin n → ℝ) (a K x m u : ℝ) :
    (∫ t, tri8Kernel p v a K x m t u) = exp (K*(u-x)^2/2-m*(u-x))*gaussianJ p v u := by
  unfold tri8Kernel
  rw [integral_mul_left,fisher_kernel_integral,← mul_assoc,← exp_add]
  congr 2
  ring

theorem gaussianM_rank_cap (hp : Law p)
    (hl : L ⊆ positiveSupport p) (hx : ∀ i ∈ L, v i ≤ x)
    (ha : 0 < a) (hb : a ≤ 1/2)
    (h1 : ((positiveSupport p).card:ℝ)*a^2 ≤ K)
    (h2 : (((positiveSupport p).card:ℝ)-(L.card:ℝ))*a^2+(1-a)^2 ≤ K) :
    deriv (gaussianM p v) (-x) < K := by
  let m := gaussianM p v (-x)
  have hi (u : ℝ) : Integrable (fun t => tri8Kernel p v a K x m t u) :=
    (fisher_kernel_integrable hp v a x m u).const_mul _
  have hp' (t u : ℝ) : 0 < tri8Kernel p v a K x m t u :=
    mul_pos (exp_pos _) (fisher_kernel_pos p v a x m t u)
  obtain ⟨R,hR⟩ := fisher_score_tail p v x m ha hb
  have hc (t b : ℝ) (hb' : b = 0 ∨ (b = tri8Kernel p v a K x m t x ∧ R ≤ t)) :
      ConvexOn ℝ (Ici x) (fun u => tri8Kernel p v a K x m t u - (u-x)^2/2 * b) := by
    apply fisher_convex (hp' t) (tri8_rank_kernel p v a K x m t)
      (tri8_rank_deriv hl hx h1 h2 m t)
    exact hb'.imp_right (fun h => ⟨h.1,by
      simpa only [tri8Score,sub_self,mul_zero,add_zero] using hR t h.2⟩)
  obtain ⟨A,hA,hconv⟩ := fisher_integral (F := tri8Kernel p v a K x m)
    hi (fun t => hp' t x) hc
  apply fisher_conclude hp v x K A hA
  simpa only [tri8_rank_integral] using hconv

theorem tri8_rank_two (hp : Law p) (hn : (positiveSupport p).card = 3)
    {j k : Fin n} (hj : 0 < p j) (hk : 0 < p k) (hne : j ≠ k)
    (hj' : v j ≤ x) (hk' : v k ≤ x) : deriv (gaussianM p v) (-x) < 0.515 := by
  have hl : ({j,k} : Finset (Fin n)) ⊆ positiveSupport p := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact mem_positiveSupport.mpr hj
    exact mem_positiveSupport.mpr hk
  have hx : ∀ i ∈ ({j,k} : Finset (Fin n)), v i ≤ x := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact hj'
    exact hk'
  apply gaussianM_rank_cap hp hl hx (a := 0.414) (by norm_num) (by norm_num)
  · norm_num [hn]
  norm_num [hn,hne]

end Selection
