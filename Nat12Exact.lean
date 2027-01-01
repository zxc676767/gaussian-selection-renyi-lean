import Nat12Terms

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {D a b : ℕ} {A c : ℝ}

theorem nat12_integral_next (A c : ℝ) (j : ℕ) :
    min12Integral (j+1) A c = min12Integral j A c +
      (min12Even A j/(2*(j:ℝ)+1)+min12Odd A c j/(2*(j:ℝ)+2)) := by
  rw [min12Integral,min12Integral,Finset.sum_range_succ]

theorem nat12_approx_next (A c : ℝ) (j : ℕ) :
    min12Approx (j+1) A c 1 = min12Approx j A c 1 + (min12Even A j+min12Odd A c j) := by
  rw [min12Approx,min12Approx,Finset.sum_range_succ]
  simp only [one_pow,mul_one,one_mul]

/-- Exact correspondence of all eight natural accumulators with the
kernel and its integral, for every truncation order. -/
theorem nat12_exact (ha : (D:ℝ)*A = -(a:ℝ))
    (hb : (D:ℝ)*(A-c^2/2) = -(b:ℝ)) (N : ℕ) :
    (nat12Den D N:ℝ)*min12Integral N A c = nat12Sum (nat12Run D a b N) (c*scoreNormalConst) ∧
    (nat12Den D N:ℝ)*min12Approx N A c 1 = nat12End (nat12Run D a b N) (c*scoreNormalConst) := by
  induction N with
  | zero => simp [min12Integral,min12Approx,nat12Run,nat12Sum,nat12End]
  | succ j ih =>
    obtain ⟨hi,he⟩ := nat12_digits ha hb j
    obtain ⟨hs,hf⟩ := nat12_update D a b j (nat12Run D a b j) (c*scoreNormalConst)
    have h₁ := nat12_base_den D j (fun k => min12Integral k A c) (by simp [min12Integral])
    have h₂ := nat12_base_den D j (fun k => min12Approx k A c 1) (by simp [min12Approx])
    dsimp only at h₁ h₂
    rw [nat12Run]
    constructor
    · rw [nat12_integral_next,mul_add,hi,h₁,ih.1,hs]
    rw [nat12_approx_next,mul_add,he,h₂,ih.2,hf]

theorem nat12_integral_eq (hD : 0 < D) (ha : (D:ℝ)*A = -(a:ℝ))
    (hb : (D:ℝ)*(A-c^2/2) = -(b:ℝ)) (N : ℕ) :
    min12Integral N A c =
      nat12Sum (nat12Run D a b N) (c*scoreNormalConst)/(nat12Den D N:ℝ) := by
  rw [eq_div_iff (nat12_den_pos hD N).ne',mul_comm]
  exact (nat12_exact ha hb N).1

theorem nat12_edge_eq (hD : 0 < D) (ha : (D:ℝ)*A = -(a:ℝ))
    (hb : (D:ℝ)*(A-c^2/2) = -(b:ℝ)) (N : ℕ) :
    min12Approx N A c 1 =
      nat12End (nat12Run D a b N) (c*scoreNormalConst)/(nat12Den D N:ℝ) := by
  rw [eq_div_iff (nat12_den_pos hD N).ne',mul_comm]
  exact (nat12_exact ha hb N).2

end Selection
