import Fill15Paper
import Upper17Law

noncomputable section
open Set Real
namespace Selection

variable {n : ℕ} [NeZero n] {p v : Fin n → ℝ} {α h : ℝ}

/-- An arbitrary realized offset vector. Three strictly ordered active
offsets suffice. No bound on either gap or on the width is needed. -/
theorem paper17_offsets (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hv : pickMass (gaussianSpace n) (rule p (fun i x => x i) v) = p)
    {i j r : Fin n} (hi : 0 < p i) (hj : 0 < p j) (hr : 0 < p r)
    (hij : v i < v j) (hjr : v j < v r) :
    ¬IsLocalMinOn gaussianWidth (full10Face α h p) p := by
  intro hm
  have hs (t : Fin n) (ht : 0 < p t) : p t = gaussianJ p v (v t) :=
    (congrFun hv t).symm.trans (pickMass_gaussianJ ht v)
  have h₁ : p i < p j := by rw [hs i hi,hs j hj]; exact gaussianJ_strictMono hp v hij
  have h₂ : p j < p r := by rw [hs j hj,hs r hr]; exact gaussianJ_strictMono hp v hjr
  have hsub : ({p i,p j,p r} : Finset ℝ) ⊆ positiveMasses p := by
    intro a ha'
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha'
    rcases ha' with rfl|rfl|rfl
    · exact mem_positiveMasses.mpr ⟨i,hi,rfl⟩
    · exact mem_positiveMasses.mpr ⟨j,hj,rfl⟩
    exact mem_positiveMasses.mpr ⟨r,hr,rfl⟩
  have hc := (Finset.card_le_card hsub).trans (gaussian15_local ha hp he hm)
  simp [h₁.ne,h₂.ne,(h₁.trans h₂).ne] at hc

/-- Joint strengthened statement of Lemmas 44, 45, 51 and 113.
After subtracting the largest offset, the three blocks have offsets
0, -x, -(x+y). The middle block can have any positive multiplicity. -/
theorem lemmas44_45_51_113 {m : ℕ} (B : Orbit11Block n 1 m 1)
    (hm : 0 < m) (ha : 1 < α) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (he : entropy α (B.ray (x/(x+y)) (x+y)) = h) :
    ¬IsLocalMinOn gaussianWidth (full10Face α h (B.ray (x/(x+y)) (x+y)))
      (B.ray (x/(x+y)) (x+y)) := by
  have hd := add_pos hx hy
  have H : Orbit11Shape 1 m 1 (x/(x+y)) :=
    ⟨by decide,by decide,div_pos hx hd,(div_lt_one hd).mpr (by linarith only [hy])⟩
  have hp := B.ray_law H.left (x/(x+y)) (x+y)
  obtain ⟨hz,hy',hx'⟩ := H.ordered hd
  have h3 := (B.levels H.left H.right hz hy' hx').three hm
  intro hmin
  have hc := gaussian15_local ha hp he hmin
  rw [Orbit11Block.ray,h3] at hc
  omega

/-- Theorem 170, including the fixed-face conclusion without a
stationarity, support-size, order-window or multiplicity restriction. -/
theorem theorem170 (ha : 1 < α) (hp : Law p) (he : entropy α p = h) :
    (IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p →
      (positiveMasses p).card ≤ 2) ∧
    ((positiveMasses p).card = 3 → ¬IsLocalMinOn gaussianWidth (full10Face α h p) p) := by
  refine ⟨gaussian15_global ha hp he,?_⟩
  intro h3 hm
  have hc := gaussian15_local ha hp he hm
  omega

end Selection