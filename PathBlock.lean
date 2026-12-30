import VariationGrouped

noncomputable section
open Real
namespace Selection
variable {n : ℕ} {u : Fin n → ℝ} {i j : Fin n} {m r : ℝ}

def blockStep (u : Fin n → ℝ) (i j : Fin n) (m r : ℝ) (k : Fin n) :=
  if k ∈ positiveSupport u then
    (if k = i then r else if k = j then 1 else -((1+r)/m)) else 0

theorem block_coordinates (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u)
    (hne : i ≠ j) (m r : ℝ) :
    blockStep u i j m r i = r ∧ blockStep u i j m r j = 1 ∧
    (∀ k ∈ middleLabels (positiveSupport u) i j, blockStep u i j m r k = -((1+r)/m)) ∧
    ∀ k, u k = 0 → blockStep u i j m r k = 0 := by
  refine ⟨by simp [blockStep,hi],by simp [blockStep,hj,hne.symm],?_,?_⟩
  · intro k hk
    simp only [middleLabels,Finset.mem_erase] at hk
    simp [blockStep,hk.1,hk.2.1,hk.2.2]
  intro k hk
  simp [blockStep,mem_positiveSupport,hk]

theorem block_dot (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u)
    (hne : i ≠ j) (hcard : ((middleLabels (positiveSupport u) i j).card : ℝ) = m)
    (hm : 0 < m) (r : ℝ) (f : Fin n → ℝ) (b : ℝ)
    (h : ∀ k ∈ middleLabels (positiveSupport u) i j, f k = b) :
    ∑ k, f k * blockStep u i j m r k = f i*r - b*(1+r) + f j := by
  obtain ⟨ha,hb,hc,_⟩ := block_coordinates hi hj hne m r
  rw [← Finset.sum_subset (Finset.subset_univ (positiveSupport u))
    (f := fun k => f k * blockStep u i j m r k) (fun k _ hk => by simp [blockStep,hk])]
  rw [grouped_diagonal hi hj hne _ (f i*r) (b*(-((1+r)/m))) (f j)
    (by rw [ha]) (fun k hk => by rw [hc k hk,h k hk]) (by rw [hb,mul_one]),hcard]
  field_simp
  ring

theorem block_tangent (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u)
    (hne : i ≠ j) (hcard : ((middleLabels (positiveSupport u) i j).card : ℝ) = m)
    (hm : 0 < m) {α b T η : ℝ} (hc : ∀ k ∈ middleLabels (positiveSupport u) i j, u k = b)
    (hT : 0 < T)
    (h : (η + T*(u i)^(α-1))*r - (η + T*b^(α-1))*(1+r) + (η + T*(u j)^(α-1)) = 0) :
    (∑ k, blockStep u i j m r k = 0) ∧
    (∑ k, (u k)^(α-1)*blockStep u i j m r k = 0) := by
  constructor
  · have he := block_dot hi hj hne hcard hm r (fun _ => 1) 1 (fun _ _ => rfl)
    simp only [one_mul] at he
    linarith
  rw [block_dot hi hj hne hcard hm r (fun k => (u k)^(α-1)) (b^(α-1))
    (fun k hk => by dsimp only; rw [hc k hk])]
  apply mul_left_cancel₀ hT.ne'
  linarith only [h]

end Selection
