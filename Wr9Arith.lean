import MillsBarrier

/-! Small reflected arithmetic for dense univariate integer polynomials.
Coefficients are in ascending order. All closed tests use kernel reduction. -/
namespace Selection

def wr9Add : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | a::xs, b::ys => (a+b)::wr9Add xs ys

def wr9Scale (k : ℤ) (xs : List ℤ) := xs.map fun t => k*t

def wr9Mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::xs, ys => wr9Add (wr9Scale a ys) (0::wr9Mul xs ys)

def wr9Der : List ℤ → List ℤ
  | [] => []
  | _::xs => wr9Add xs (0::wr9Der xs)

def wr9Check (xs ys : List ℤ) :=
  (wr9Add xs (wr9Scale (-1) ys)).all (fun a => a == 0)

noncomputable section
def wr9 (t : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::xs => a + t*wr9 t xs

theorem wr9_add (x : ℝ) (u v : List ℤ) :
    wr9 x (wr9Add u v) = wr9 x u + wr9 x v := by
  induction u generalizing v with
  | nil => rw [wr9Add,wr9,zero_add]
  | cons a u ih =>
    cases v with
    | nil => simp only [wr9Add,wr9,add_zero]
    | cons b v =>
      simp only [wr9Add,wr9,ih,Int.cast_add]
      ring

theorem wr9_scale (x : ℝ) (k : ℤ) (v : List ℤ) :
    wr9 x (wr9Scale k v) = k*wr9 x v := by
  unfold wr9Scale
  induction v with
  | nil => simp [wr9]
  | cons a v ih =>
    simp only [List.map_cons,wr9,ih,Int.cast_mul]
    ring

theorem wr9_mul (x : ℝ) (u v : List ℤ) :
    wr9 x (wr9Mul u v) = wr9 x u * wr9 x v := by
  induction u with
  | nil => simp [wr9,wr9Mul]
  | cons a u ih =>
    simp only [wr9Mul,wr9_add,wr9_scale,wr9,Int.cast_zero,ih]
    ring

theorem wr9_diff (x : ℝ) (u : List ℤ) :
    HasDerivAt (fun t => wr9 t u) (wr9 x (wr9Der u)) x := by
  induction u with
  | nil => simpa [wr9,wr9Der] using hasDerivAt_const x (0:ℝ)
  | cons a u ih =>
    simp only [wr9Der,wr9_add,wr9,Int.cast_zero,zero_add]
    simpa using (((hasDerivAt_id' x).mul ih).const_add (a:ℝ))

theorem wr9_zero (x : ℝ) (u : List ℤ) (h : u.all (fun a => a == 0) = true) :
    wr9 x u = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    rw [wr9,h.1,Int.cast_zero,ih h.2,mul_zero,add_zero]

theorem wr9_check {u v : List ℤ} (h : wr9Check u v = true) (x : ℝ) :
    wr9 x u = wr9 x v := by
  have he := wr9_zero x (wr9Add u (wr9Scale (-1) v)) h
  rw [wr9_add,wr9_scale,Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

end
end Selection
