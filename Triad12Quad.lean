import Triad12Kernel
import Quad10Jobs

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {x : ℤ}

theorem triad12_group_eq (x : ℤ) (i n : ℕ) :
    triad12Group x i n = (quad10Group (arc10Unit x) (arc10Unit (-12000)) triad12One i n,
      quad10Group (arc10Unit x) (arc10Unit (-12000)) cert8BoxL i n,
      quad10Group (arc10Unit x) (arc10Unit (-12000)) cert8BoxQ i n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [triad12Group,ih];rfl

theorem triad12_sum_eq (x : ℤ) (n : ℕ) :
    triad12Sum x n = (quad10Total (arc10Unit x) (arc10Unit (-12000)) triad12One n,
      quad10Total (arc10Unit x) (arc10Unit (-12000)) cert8BoxL n,
      quad10Total (arc10Unit x) (arc10Unit (-12000)) cert8BoxQ n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [triad12Sum,ih,triad12_group_eq];rfl

def Triad12In (A : Cert8Box) (s : ℝ) : Prop :=
  (A.1:ℝ)-10^82 ≤ s*10^100 ∧ s*10^100 ≤ (A.2:ℝ)+10^82

theorem triad12_in {f : ℝ → ℝ} {G : Cert8Box → Cert8Box}
    (hx : 0 ≤ x) (hf : Quad10Fit f)
    (hg : ∀ {t : ℝ} {T : Cert8Box}, Cert8In T t → Cert8In (G T) (f t)) :
    Triad12In (quad10Total (arc10Unit x) (arc10Unit (-12000)) G 16)
      (arc10I (x/1000) univ f) := by
  have ha : Cert8In (arc10Unit (-12000)) (-12) := by
    convert quad10_unit (-12000) using 1
    norm_num
  have h1 := quad10_in (quad10_unit x) ha hg
  have h2 := quad10_ray hf (show (0:ℝ) ≤ x/1000 by positivity)
    (show (-12:ℝ) ∈ Icc (-12:ℝ) 5 from ⟨le_rfl,by norm_num⟩)
  rw [Quad10Ray,if_pos rfl,abs_le] at h2
  unfold Cert8In cert8DenX at h1
  push_cast at h1
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

theorem triad12_raw (hx : 0 ≤ x) :
    Triad12In (triad12Sum x 16).1 (arc10I (x/1000) univ (fun _ => 1)) ∧
    Triad12In (triad12Sum x 16).2.1 (arc10I (x/1000) univ millsL) ∧
    Triad12In (triad12Sum x 16).2.2 (arc10I (x/1000) univ millsQ) := by
  rw [triad12_sum_eq]
  have h1 : Quad10Fit (fun _ => 1) :=
    ⟨1,0,0,0,by ext t;simp [quad10F],by norm_num,by norm_num,by norm_num,by norm_num⟩
  have h2 : Quad10Fit millsL :=
    ⟨0,1,0,0,by ext t;simp [quad10F],by norm_num,by norm_num,by norm_num,by norm_num⟩
  have h3 : Quad10Fit millsQ :=
    ⟨0,0,1,0,by ext t;simp [quad10F],by norm_num,by norm_num,by norm_num,by norm_num⟩
  exact ⟨triad12_in (G := triad12One) hx h1 (fun _ => by simpa using cert8_box_const 1),
    triad12_in hx h2 (fun h => h.millsL),triad12_in hx h3 (fun h => h.millsQ)⟩

end Selection
