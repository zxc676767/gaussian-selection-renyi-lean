import Min12Curvature

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} {p c : Fin n → ℝ} {i j k : Fin n} {α h T η : ℝ}

def min12Dir (i j k : Fin n) (x y : ℝ) (l : Fin n) :=
  (if l=i then y else 0)+(if l=j then x else 0)+(if l=k then -(x+y) else 0)

theorem min12_zero (i j k : Fin n) (x y : ℝ) :
    ∑ l, min12Dir i j k x y l = 0 := by
  simp [min12Dir,Finset.sum_add_distrib]
  ring

theorem min12_weighted (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hc : ∀ l ∈ positiveSupport p, c l = η+T*(p l)^(α-1)) :
    ∑ l, (p l)^(α-1)*min12Dir i j k (c i-c k) (c k-c j) l = 0 := by
  simp only [min12Dir,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  rw [hc i (mem_positiveSupport.mpr hi), hc j (mem_positiveSupport.mpr hj),
    hc k (mem_positiveSupport.mpr hk)]
  ring

theorem min12_off_face (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k) (x y : ℝ)
    (l : Fin n) (hl : p l = 0) : min12Dir i j k x y l = 0 := by
  have h1 : l ≠ i := fun e => hi.ne' (e ▸ hl : p i = 0)
  have h2 : l ≠ j := fun e => hj.ne' (e ▸ hl : p j = 0)
  have h3 : l ≠ k := fun e => hk.ne' (e ▸ hl : p k = 0)
  simp [min12Dir,h1,h2,h3]

def min12EntropyCost (α T : ℝ) (p : Fin n → ℝ) (i j k : Fin n) (x y : ℝ) :=
  T*(α-1)*((p i)^(α-1-1)*y^2+(p j)^(α-1-1)*x^2+(p k)^(α-1-1)*(x+y)^2)

set_option maxHeartbeats 500000 in
theorem min12_face_sum (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x y A B α T : ℝ) :
    let v := min12Outer i j A B
    let d := min12Dir i j k x y
    (∑ l ∈ positiveSupport p,
      (T*(α-1)*(p l)^(α-1-1)*(d l)^2 - 2*v l*d l)) =
    min12EntropyCost α T p i j k x y - 2*A*y - 2*B*x := by
  rw [tri8_support hn hi hj hk hij hik hjk]
  simp [min12Dir,min12Outer,min12EntropyCost,hij,hij.symm,hik,hik.symm,hjk,hjk.symm]
  ring

variable [NeZero n]

theorem PriceSolution.min12_test (hs : PriceSolution α h p c) (ha : 1 < α)
    (hn : (positiveSupport p).card = 3)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hne : p i ≠ p j) (hik : i ≠ k) (hjk : j ≠ k)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p)
    (hc : ∀ l ∈ positiveSupport p, c l = η+T*(p l)^(α-1)) (A B : ℝ) :
    let x := c i-c k
    let y := c k-c j
    2*A*y + 2*B*x ≤ min12EntropyCost α T p i j k x y +
      min12Edge (c i) (c j) (c k)*(A-B)^2 +
      min12Edge (c i) (c k) (c j)*A^2 + min12Edge (c j) (c k) (c i)*B^2 := by
  have hij : i ≠ j := fun e => hne (congrArg p e)
  have hd := min12_zero i j k (c i-c k) (c k-c j)
  have he := min12_weighted hi hj hk hc
  obtain ⟨u,w,h0,hw0,hc',hf,hv,hw⟩ := path_face hs.law hi hj hne ha hd he
    (min12_off_face hi hj hk _ _)
  subst p
  obtain ⟨r,hr⟩ := active_exists hs.law
  rw [hs.level] at hf
  have hh := hs.variation_second (w := w) hr ha hm hc' hf
    (hv.mono fun _ ht l _ => ht l) (fun l _ => hw l) hc
    (Eventually.of_forall (min12_rate_outer hr hij c A B))
    (min12_hessian hn hi hj hk hij hik hjk c A B)
  rw [hw0,min12_face_sum hn hi hj hk hij hik hjk] at hh
  dsimp only
  linarith only [hh]

end Selection
