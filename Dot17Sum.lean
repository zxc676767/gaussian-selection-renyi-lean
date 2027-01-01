import Dot17Error

noncomputable section
namespace Selection

def dot17Nat (w u v : Dot17Vector) : ℕ :=
  ∑ k ∈ Finset.range 28, ∑ i ∈ Finset.range 64, w k i * u k i * v k i

def Dot17Check (p : ℕ) (w u v : Dot17Vector) : Prop :=
  dot17Nat w u v ≤ p*10^80+10^80 ∧ p*10^80 ≤ dot17Nat w u v+10^80

variable {w u v : Dot17Vector} {a b : ℝ} {p : ℕ}

theorem dot17_integral (hw : Dot17Weights w) (hu : Dot17Phi u a) (hv : Dot17Phi v b) :
    |quad17Approx a b - (dot17Nat w u v:ℝ)/10^108| ≤ 28*(64*(41/10^36)) := by
  unfold quad17Approx quad17Grid quad17Sum dot17Nat
  simp only [Nat.cast_sum,Finset.sum_div,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 64*(41/10^36)) (fun k hk => ?_)).trans_eq (by simp)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 41/10^36) (fun i hi => ?_)).trans_eq (by simp)
  exact dot17_term hw hu hv (Finset.mem_range.mp hk) (Finset.mem_range.mp hi)

theorem dot17_sample (hw : Dot17Weights w) (hu : Dot17Phi u a) (hv : Dot17Phi v b)
    (hc : Dot17Check p w u v) : Bound17Sample p a b := by
  have hh := abs_le.mp (dot17_integral hw hu hv)
  have h1 : (dot17Nat w u v:ℝ) ≤ (p:ℝ)*10^80+10^80 := by exact_mod_cast hc.1
  have h2 : (p:ℝ)*10^80 ≤ (dot17Nat w u v:ℝ)+10^80 := by exact_mod_cast hc.2
  unfold Bound17Sample
  rw [abs_le]
  constructor <;> linarith only [hh,h1,h2]

end Selection
