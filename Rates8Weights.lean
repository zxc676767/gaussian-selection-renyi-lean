import Rates8Panel
import Cert8Moments
import Cert8BoxPhi
import Cert8Roots

/-! Transport integer root witnesses to the weights of the actual quadrature. -/
noncomputable section
namespace Selection

def cert8CutTest (f : ℤ → Cert8Box) (c : ℤ) :=
  cert8RootBox (cert8BoxPhi (cert8BoxRat c 1000)) (f c)

def cert8PointTest (g : ℕ → Fin 64 → Cert8Box) (i : ℕ) (j : Fin 64) :=
  cert8RootBox (cert8BoxPhi (cert8T i j)) (g i j)

def rates8Fold (f : ℤ → Cert8Box) : List (ℤ × ℕ) → Cert8Box
  | [] => cert8BoxConst 1
  | (c,m)::xs => cert8BoxMul (rates8Fold f xs) (cert8Quick (f c) m 12)

def cert8Factor (f : ℤ → Cert8Box) (i : ℕ) := rates8Fold f (cert8Remaining i)

def cert8Weights (f : ℤ → Cert8Box) (g : ℕ → Fin 64 → Cert8Box) : Cert8Weights :=
  fun i j => cert8BoxMul (cert8BoxMul (cert8BoxMul (cert8Panel i) (cert8W j))
    (cert8Factor f i)) (cert8Quick (g i j) (cert8PanelRate i) 12)

theorem rates8_fold {f : ℤ → Cert8Box} (xs : List (ℤ × ℕ))
    (hc : ∀ a ∈ xs, cert8CutTest f a.1 = true) :
    Cert8In (rates8Fold f xs) (xs.map rates8Term).prod := by
  induction xs with
  | nil =>
    simp only [rates8Fold,List.map_nil,List.prod_nil]
    simpa only [Int.cast_one] using cert8_box_const 1
  | cons a xs ih =>
    obtain ⟨c,m⟩ := a
    have hc' : cert8CutTest f c = true := hc (c,m) (List.mem_cons_self _ _)
    have hr : Cert8In (cert8BoxRat c 1000) ((c:ℝ)/1000) := by
      simpa only [Int.cast_ofNat] using cert8_box_rat c 1000 (by norm_num)
    have hs := hr.phi.root (gaussianPhi_pos _).le (r := f c) hc'
    have ht := ih (fun b hb => hc b (List.mem_cons_of_mem _ hb))
    rw [rates8Fold,List.map_cons,List.prod_cons,mul_comm]
    exact ht.mul (cert8_milli (gaussianPhi_pos _).le hs m)

theorem cert8_weights {f : ℤ → Cert8Box} {g : ℕ → Fin 64 → Cert8Box}
    (hc : ∀ i < 55, ∀ a ∈ cert8Remaining i, cert8CutTest f a.1 = true)
    (hp : ∀ i < 55, ∀ j : Fin 64, cert8PointTest g i j = true) :
    Cert8WeightSpec (cert8Weights f g) := by
  intro i hi j
  have hf := rates8_fold (cert8Remaining i) (hc i hi)
  have hs := (cert8_T i j).phi.root (gaussianPhi_pos _).le (r := g i j) (hp i hi j)
  rw [grid_fixed_panel_weight hi j,gridFixedPanelWeight,cert8_panel_factor,cert8_panel_rate]
  exact (((cert8_panel i).mul (cert8_W j)).mul hf).mul
    (cert8_milli (gaussianPhi_pos _).le hs (cert8PanelRate i))

end Selection
