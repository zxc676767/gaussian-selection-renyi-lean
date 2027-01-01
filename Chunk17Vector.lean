import Chunk17Split
import Pack17Apply

namespace Selection
set_option exponentiation.threshold 2048

def chunk17L (L : ℕ) (w u : Dot17Vector) (k : ℕ) : Bool :=
  decide (chunk17Part pack17Base L k =
    pack17Low pack17Base (fun i => w k i * u k i) 64)

def chunk17R (L : ℕ) (u : Dot17Vector) (k : ℕ) : Bool :=
  decide (chunk17Part pack17Base L (27-k) =
    pack17High pack17Base (u k) 64)

theorem chunk17_coordinates (k i : ℕ) (hi : i < 64) :
    (64*k+i)/64 = k ∧ (64*k+i)%64 = i := by
  rw [Nat.mul_add_div (by norm_num : 0 < 64),Nat.div_eq_of_lt hi,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
  exact ⟨rfl,rfl⟩

theorem chunk17_same_low {n q : ℕ} {u v : ℕ → ℕ} (h : ∀ i < n, u i = v i) :
    pack17Low q u n = pack17Low q v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack17Low,pack17Low,ih (fun i hi => h i (by omega)),h n (by omega)]

theorem chunk17_same_high {n q : ℕ} {u v : ℕ → ℕ} (h : ∀ i < n, u i = v i) :
    pack17High q u n = pack17High q v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack17High,pack17High,ih (fun i hi => h i (by omega)),h n (by omega)]

theorem chunk17_left {L : ℕ} {w u : Dot17Vector} (hL : L < pack17Base^1792)
    (h : ∀ k < 28, chunk17L L w u k = true) : L = pack17Left w u := by
  apply chunk17_forward _ _ _ hL
  intro k hk
  have he := of_decide_eq_true (h k hk)
  refine he.trans (chunk17_same_low ?_)
  intro i hi
  obtain ⟨hd,hm⟩ := chunk17_coordinates k i hi
  rw [hd,hm]

theorem chunk17_right {L : ℕ} {u : Dot17Vector} (hL : L < pack17Base^1792)
    (h : ∀ k < 28, chunk17R L u k = true) : L = pack17Right u := by
  apply chunk17_backward _ _ _ hL
  intro k hk
  have he := of_decide_eq_true (h k hk)
  refine he.trans (chunk17_same_high ?_)
  intro i hi
  obtain ⟨hd,hm⟩ := chunk17_coordinates k i hi
  rw [hd,hm]

def chunk17Seven (f : ℕ → Bool) (t : ℕ) := (List.range 7).all fun i => f (7*t+i)

theorem chunk17_join {f : ℕ → Bool}
    (a : chunk17Seven f 0 = true) (b : chunk17Seven f 1 = true)
    (c : chunk17Seven f 2 = true) (d : chunk17Seven f 3 = true) :
    ∀ j < 28, f j = true := by
  have h : ∀ k < 4, chunk17Seven f k = true := by
    intro k hk
    interval_cases k
    · exact a
    · exact b
    · exact c
    · exact d
  intro j hj
  have h' := h (j/7) (by omega)
  simp only [chunk17Seven,List.all_eq_true,List.mem_range] at h'
  have h'' := h' (j%7) (by omega)
  rwa [Nat.div_add_mod] at h''

end Selection
