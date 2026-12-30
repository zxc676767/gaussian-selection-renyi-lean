import Wr9Arith
namespace Selection

def wr9Linear (a b : ℤ) (u : List ℤ) :=
  wr9Add (wr9Scale a u) (0::wr9Scale b u)

def wr9Pair (a b d : ℤ) : List ℤ → List ℤ × List ℤ
  | [] => ([],[1])
  | z::xs =>
    let r := wr9Pair a b d xs
    (wr9Add (wr9Scale z r.2) (wr9Linear a b r.1),wr9Linear d d r.2)

def wr9Positive : List ℤ → Bool
  | [] => false
  | a::xs => decide (0 < a) && xs.all fun k => decide (0 ≤ k)

def wr9Test (a b : ℤ) (u : List ℤ) := wr9Positive (wr9Pair a b 1000 u).1

noncomputable section
theorem wr9_linear (a b : ℤ) (u : List ℤ) (x : ℝ) :
    wr9 x (wr9Linear a b u) = (a+b*x)*wr9 x u := by
  rw [wr9Linear,wr9_add,wr9_scale,wr9,Int.cast_zero,wr9_scale]
  ring

theorem wr9_pair (a b d : ℤ) (u : List ℤ) (x : ℝ) (hd : 0 < d+d*x) :
    let r := wr9Pair a b d u
    0 < wr9 x r.2 ∧
    (d+d*x)*wr9 x r.1 = wr9 ((a+b*x)/(d+d*x)) u * wr9 x r.2 := by
  induction u with
  | nil => simp [wr9Pair,wr9]
  | cons z u ih =>
    dsimp only [wr9Pair]
    obtain ⟨hr,he⟩ := ih
    simp only [wr9_add,wr9_scale,wr9_linear,wr9]
    refine ⟨mul_pos hd hr,?_⟩
    rw [add_mul (z:ℝ),mul_mul_mul_comm ((_ + _*x) / ((d:ℝ)+d*x)) _ ((d:ℝ)+d*x) _,div_mul_cancel₀ _ hd.ne',← he]
    ring

theorem wr9_pos {u : List ℤ} (h : wr9Positive u = true) {x : ℝ} (hx : 0 ≤ x) :
    0 < wr9 x u := by
  have hn (v : List ℤ) (hv : (v.all fun k => decide (0 ≤ k)) = true) : 0 ≤ wr9 x v := by
    induction v with
    | nil => exact le_refl _
    | cons a v ih =>
      simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hv
      rw [wr9]
      exact add_nonneg (Int.cast_nonneg.mpr hv.1) (mul_nonneg hx (ih hv.2))
  cases u with
  | nil => contradiction
  | cons z u =>
    simp only [wr9Positive,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [wr9]
    exact add_pos_of_pos_of_nonneg (Int.cast_pos.mpr h.1) (mul_nonneg hx (hn u h.2))

theorem wr9_test {a b : ℤ} {u : List ℤ} (h : wr9Test a b u = true)
    (x : ℝ) (hl : a ≤ 1000*x) (hr : 1000*x < b) : 0 < wr9 x u := by
  let t := (1000*x-a)/(b-1000*x)
  have ht := div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr hr).le
  have hd : 0 < (1000:ℝ)+1000*t := by unfold t;positivity
  have he : ((a:ℝ)+b*t)/(1000+1000*t) = x := by
    rw [div_eq_iff hd.ne']
    have ht' : t*(b-1000*x) = 1000*x-a := div_mul_cancel₀ _ (sub_pos.mpr hr).ne'
    linarith only [ht']
  have hm := wr9_pair a b 1000 u t (by simpa using hd)
  norm_num only [Int.cast_ofNat] at hm
  obtain ⟨hz,hz'⟩ := hm
  rw [he] at hz'
  apply pos_of_mul_pos_left _ hz.le
  rw [← hz']
  exact mul_pos hd (wr9_pos h ht)

end
end Selection
