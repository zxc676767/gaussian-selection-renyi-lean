import Run18ValueMax
import Run18ValueError
import Run18ValueMove
import Run18ValueRatio

/-! An explicit approximation to the extremal value using only the order,
the dimension and the entropy. No two-level root occurs in the statement. -/
noncomputable section
open Real Set
namespace Selection

def value18E (a h : ℝ) (m : ℕ) :=
  √(2*π)/barrier18K m + value18D a h m*(barrier18K m + value18B (value18R a h))

theorem value18_effective {n : ℕ} [NeZero n] {a h : ℝ}
    (hn : 2 < n) (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hd : 0.92 ≤ (a-1)^2 * log n) (hk : 1 ≤ barrier18K (n-1)) :
    |orbit11Answer true n a h - value18Main (barrier18K (n-1)) (value18R a h)| ≤
      value18E a h (n-1) := by
  obtain ⟨p,b,c,hp,ht,hr,he⟩ := value18_maximizer (n := n) (by omega) ha hh hd
  obtain ⟨hx,hy⟩ := value18_ratio (by omega) ha hh.1 hr
  have hb := (value18_shape (by omega) hp ht).1
  rw [he]
  exact (abs_sub_le _ _ _).trans
    (add_le_add (value18_error hn hp ht) (value18_move hk (value18_level ha hh.1).1 hb hx hy))

end Selection
