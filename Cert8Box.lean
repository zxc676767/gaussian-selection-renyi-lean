import Cert8Horner
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Directed integer enclosures on the shared 100-decimal-place grid. -/
namespace Selection

abbrev Cert8Box := ℤ × ℤ

def Cert8In (a : Cert8Box) (x : ℝ) : Prop :=
  (a.1:ℝ) ≤ x*cert8DenX ∧ x*cert8DenX ≤ a.2

def cert8BoxDiv (l u d : ℤ) : Cert8Box := (l/d,u/d+1)
def cert8BoxRat (m n : ℤ) : Cert8Box :=
  cert8BoxDiv (m*cert8DenX) (m*cert8DenX) n
def cert8BoxConst (m : ℤ) : Cert8Box :=
  (m*cert8DenX,m*cert8DenX)

theorem cert8_denpos : 0 < (cert8DenX:ℝ) := by norm_num [cert8DenX]

theorem cert8_div_mod (m d : ℤ) (hd : 0 < d) :
    ((m/d:ℤ):ℝ)*d ≤ m ∧ (m:ℝ) ≤ (((m/d:ℤ):ℝ)+1)*d := by
  have h1 : (m/d)*d ≤ m := by
    linarith only [Int.emod_add_ediv' m d,Int.emod_nonneg m hd.ne']
  have h2 : m ≤ (m/d+1)*d := by
    linarith only [Int.emod_add_ediv' m d,Int.emod_lt_of_pos m hd]
  exact_mod_cast And.intro h1 h2

theorem cert8_box_div {l u d : ℤ} {x : ℝ} (hd : 0 < d)
    (hl : (l:ℝ) ≤ x*cert8DenX*d) (hu : x*cert8DenX*d ≤ u) :
    Cert8In (cert8BoxDiv l u d) x := by
  have hp : (0:ℝ) < d := Int.cast_pos.mpr hd
  simp only [Cert8In,cert8BoxDiv,Int.cast_add,Int.cast_one]
  exact ⟨le_of_mul_le_mul_right ((cert8_div_mod _ _ hd).1.trans hl) hp,
    le_of_mul_le_mul_right (hu.trans (cert8_div_mod _ _ hd).2) hp⟩

theorem cert8_box_rat (m n : ℤ) (hn : 0 < n) :
    Cert8In (cert8BoxRat m n) ((m:ℝ)/n) := by
  have he : (↑(m*cert8DenX:ℤ):ℝ) = (m:ℝ)/n*cert8DenX*n := by
    push_cast
    rw [mul_right_comm,div_mul_cancel₀ _ (Int.cast_pos.mpr hn).ne']
  exact cert8_box_div hn he.le he.ge

theorem cert8_box_const (m : ℤ) : Cert8In (cert8BoxConst m) m := by
  simp [Cert8In,cert8BoxConst]

theorem Cert8In.add {a b : Cert8Box} {x y : ℝ}
    (ha : Cert8In a x) (hb : Cert8In b y) : Cert8In (a+b) (x+y) := by
  simp only [Cert8In,Prod.fst_add,Prod.snd_add,Int.cast_add,add_mul]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

def cert8BoxSub (a b : Cert8Box) : Cert8Box := (a.1-b.2,a.2-b.1)

theorem Cert8In.sub {a b : Cert8Box} {x y : ℝ}
    (ha : Cert8In a x) (hb : Cert8In b y) : Cert8In (cert8BoxSub a b) (x-y) := by
  simp only [Cert8In,cert8BoxSub,Int.cast_sub,sub_mul]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

theorem cert8_box_zero : Cert8In 0 0 := by simp [Cert8In]

theorem cert8_box_sum {ι : Type*} {s : Finset ι} {a : ι → Cert8Box} {f : ι → ℝ}
    (h : ∀ i ∈ s, Cert8In (a i) (f i)) : Cert8In (∑ i ∈ s, a i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cert8_box_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Selection
