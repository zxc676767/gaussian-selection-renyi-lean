import Run18TraceChargeLimit
import Run18TailMassAtom

/-! Leading power loss in the ambient one-leader law. No optimizer hypothesis is needed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trtrans18_leader (n : ℕ) (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto g F (𝓝 m)) :
    Tendsto (fun i => (1-tracech18L n (b i) (g i) ^ (1+b i))/centerlaw18R (b i))
      F (𝓝 ((n:ℝ)*m)) := by
  have ht : Tendsto (fun i => (1-tracech18L n (b i) (g i))/centerlaw18R (b i))
      F (𝓝 ((n:ℝ)*m)) := by
    apply (hg.const_mul (n:ℝ)).congr'
    filter_upwards with i
    rw [tracech18L,sub_sub_cancel,mul_left_comm,mul_div_cancel_left₀ _ (centerlaw18_radius _).ne']
  have hl := (((tendsto_nhdsWithin_iff.mp hb).1.const_add 1).mul ht)
  rw [add_zero,one_mul] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hl ?_ ?_
  · filter_upwards [tailcurve18_path n hp hb hg,(tendsto_nhdsWithin_iff.mp hb).2] with i hi hu
    exact div_le_div_of_nonneg_right (sub_le_sub_left
      (rpow_le_self_of_le_one (tracech18_pos hi).le (tracech18_small hi)
        (le_add_of_nonneg_right (le_of_lt hu))) _) (centerlaw18_radius _).le
  filter_upwards [tailcurve18_path n hp hb hg,(tendsto_nhdsWithin_iff.mp hb).2] with i hi hu
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (centerlaw18_radius _).le
  exact sub_le_comm.mp (tailmass18_top (tracech18_pos hi).le hu)

end Selection
