import Class15Cut

noncomputable section
open Real
namespace Selection

def band15Base (h : ℝ) := max 1 ⌈exp h⌉₊

instance band15Base_neZero (h : ℝ) : NeZero (band15Base h) :=
  ⟨by have : 1 ≤ band15Base h := le_max_left _ _; omega⟩

def band15Cap (α h : ℝ) : ℕ :=
  if 0 < h then stable11Limit (band15Base h) α h else 1

variable {n r s : ℕ} {α h : ℝ}

theorem band15_base (h : ℝ) : h ≤ log (band15Base h) := by
  have h1 : 1 ≤ band15Base h := le_max_left _ _
  have he : exp h ≤ (band15Base h:ℝ) :=
    Nat.ceil_le.mp (le_max_right 1 ⌈exp h⌉₊)
  exact (le_log_iff_exp_le (Nat.cast_pos.mpr h1)).mpr he

theorem band15_cap (α h : ℝ) : 1 ≤ band15Cap α h := by
  unfold band15Cap
  split
  · exact le_trans (by decide : 1 ≤ 3) ((le_max_left 3 _).trans (le_max_left _ _))
  exact le_rfl

theorem band15_small (hh : ¬ 0 < h) (t : List12Slot n h r) : r = 1 := by
  have hr := t.1
  rcases t.2.2 with e|e
  · by_contra hne
    have ht : 1 < (r:ℝ) := by exact_mod_cast (show 1 < r by omega)
    exact hh (e.symm ▸ log_pos ht)
  exact (hh e.1).elim

theorem band15_win [NeZero n] (ha : 1 < α) :
    List12Win n α h r ↔ List12Win (min n (band15Cap α h)) α h r := by
  have hn := NeZero.pos n
  unfold band15Cap
  split
  next hh =>
    let d := stable11Limit (band15Base h) α h
    change List12Win n α h r ↔ List12Win (min n d) α h r
    rcases le_total n d with hn'|hn'
    · rw [min_eq_left hn']
    have hd : 3 ≤ d := (le_max_left 3 _).trans (le_max_left _ _)
    haveI : NeZero d := ⟨by omega⟩
    have he := (gaussian_stable11 ha le_rfl hh le_rfl (band15_base h) (le_refl d) hn').2
    rw [min_eq_right hn',list12_win_iff ha,list12_win_iff ha,←orbit11_supports_iff ha,
      ←orbit11_supports_iff ha,he]
  next hh =>
    rw [min_eq_right (show 1 ≤ n from hn)]
    constructor
    · intro w
      exact cut15_down w (band15_small hh w.1).le hn
    intro w
    refine ⟨⟨w.1.1,w.1.2.1.trans hn,w.1.2.2⟩,fun s hs => ?_⟩
    rw [band15_small hh hs,band15_small hh w.1]

end Selection