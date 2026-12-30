import ZoneCos

/-! Exactness on cosine expansions, and a uniform stability estimate
for the interpolation operator at the first-kind Chebyshev nodes. -/
noncomputable section
open Real Finset
namespace Selection

def zoneCosFit (N : ℕ) (a : ℕ → ℝ) (t : ℝ) :=
  ∑ i ∈ range N, a i * cos ((i:ℝ)*t)

def zoneCoeff (N : ℕ) (v : ℕ → ℝ) (i : ℕ) :=
  (zoneScale i * ∑ j ∈ range N, v j * cos ((i:ℝ)*zoneAngle N j)) / (N:ℝ)

variable {i N : ℕ} {v a : ℕ → ℝ} {E : ℝ}

theorem zone_coeff_exact (a : ℕ → ℝ) (hi : i < N) :
    zoneCoeff N (fun j => zoneCosFit N a (zoneAngle N j)) i = a i := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  unfold zoneCoeff zoneCosFit
  rw [div_eq_iff hn.ne']
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  calc
    _ = ∑ k ∈ range N, a k * (if i=k then (N:ℝ) else 0) := by
      refine sum_congr rfl fun k hk => ?_
      rw [← zone_orth hi (mem_range.mp hk),Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by simp [mul_ite,hi]

theorem zone_sum_cos {b : ℕ → ℝ} (t : ℕ → ℝ)
    (h : ∀ i < N, |b i| ≤ E) :
    |∑ i ∈ range N, b i * cos (t i)| ≤ (N:ℝ)*E := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ range N, E := by
      refine sum_le_sum fun j hj => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (h j (mem_range.mp hj))
    _ = _ := by simp

theorem zone_coeff_error (hi : i < N)
    (ht : ∀ j < N, |v j - zoneCosFit N a (zoneAngle N j)| ≤ E) :
    |zoneCoeff N v i - a i| ≤ 2*E := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have h := zone_sum_cos (fun j => (i:ℝ)*zoneAngle N j) ht
  have hs : |zoneScale i| ≤ 2 := by unfold zoneScale;split <;> norm_num
  have he : zoneCoeff N v i - a i =
      zoneCoeff N (fun j => v j-zoneCosFit N a (zoneAngle N j)) i := by
    conv_lhs => rhs;rw [← zone_coeff_exact a hi]
    unfold zoneCoeff
    simp only [← sub_div,← mul_sub,← sum_sub_distrib,sub_mul]
  rw [he,zoneCoeff,abs_div,abs_mul,abs_of_pos hn,div_le_iff₀ hn]
  exact (mul_le_mul hs h (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem zone_fit_error (t : ℝ)
    (ht : ∀ j < N, |v j-zoneCosFit N a (zoneAngle N j)| ≤ E) :
    |zoneCosFit N (zoneCoeff N v) t-zoneCosFit N a t| ≤ 2*N*E := by
  have hs := zone_sum_cos (b := fun i => zoneCoeff N v i - a i)
    (fun i => (i:ℝ)*t) (N := N) (E := 2*E) (fun _ hi => zone_coeff_error hi ht)
  unfold zoneCosFit
  rw [← sum_sub_distrib]
  simp only [sub_mul] at hs
  exact hs.trans_eq (by ring)

end Selection
