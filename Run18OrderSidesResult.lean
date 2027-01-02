import Run18OrderSidesForce

/-! A direct transition supplies an open rectangle on which the middle-half penalty and both integrated deficits vanish at one fixed witness. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b s t δ : ℝ} {i j r : ℕ} {right : Bool}
variable [NeZero n]

def ordersides18P (x y h : ℝ) := max (|2*h-x-y| - (y-x)/2) 0

theorem ordersides18_middle (hxy : x < y) (he : ordersides18P x y h = 0) :
    h ∈ Ioo x y := by
  unfold ordersides18P at he
  have ht := (le_max_left _ _).trans_eq he
  obtain ⟨hl,hr⟩ := abs_le.mp (sub_nonpos.mp ht)
  constructor <;> linarith

theorem ordersides18_result (hb : 0 < b) (hh : h ∈ Ioo 0 (log n)) :
    ∃ d > 0, ∀ x ∈ Ioo (h-d) (h-d/2), ∀ y ∈ Ioo (h+d/2) (h+d),
      0 < x ∧ x < y ∧ y < log n ∧ ordersides18P x y h = 0 ∧
      orderarea18I n (twinjump18J false n (1+b) h) b x h = 0 ∧
      orderarea18I n (twinjump18J true n (1+b) h) b h y = 0 := by
  obtain ⟨d,hd,h₁,h₂,hl,hr⟩ := ordersides18_window (lt_add_of_pos_right 1 hb) hh
  refine ⟨d,hd,?_⟩
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
  have h₀ : 0 < x := by linarith
  have hu : y < log n := hy'.trans_le h₂
  refine ⟨h₀,by linarith,hu,?_,(orderarea18_zero hb h₀.le hh.2.le _).mpr ?_,
    (orderarea18_zero hb hh.1.le hu.le _).mpr ?_⟩
  · unfold ordersides18P
    exact max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨by linarith,by linarith⟩))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [hl t ⟨hx.trans ht.1,ht.2⟩]
    exact mem_singleton _
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [hr t ⟨ht.1,ht.2.trans hy'⟩]
  exact mem_singleton _

end Selection
