import Min12Restriction
import Anchor11Final
import Inter11FourHalf

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

/-- All three entries are explicit bounded-interval integrals of elementary
functions and the standard Gaussian CDF. -/
def min12A (x y : ℝ) := tri8Prob x (x+y)
def min12B (x y : ℝ) := tri8Prob (-x) y
def min12C (x y : ℝ) := tri8Prob (-(x+y)) (-y)

def Min12Region (x y : ℝ) : Prop :=
  let a := min12A x y
  let b := min12B x y
  let c := min12C x y
  0 < x ∧ x < 16/9 ∧ 0 < y ∧ x+y < 4 ∧
    0.001 < c ∧ c < b ∧ b < a ∧ a+b+c = 1 ∧
    log (a/b) < 2 ∧ log (b/c) < 6 ∧
    (21/4 ≤ log (b/c) → a < 1.25*b)

def Min12Pass (x y : ℝ) : Prop :=
  ∃ d > (0:ℝ), min12Score (min12A x y) (min12B x y) (min12C x y) x y d ≤ 0 ∧
    0 < min12Surplus (min12A x y) (min12B x y) (min12C x y) x y d

variable {n : ℕ} [NeZero n] {p v : Fin n → ℝ} {i j k : Fin n} {α h : ℝ}

omit [NeZero n] in
theorem PriceSolution.min12_labels (hs : PriceSolution α h p v)
    (hn : (positiveSupport p).card = 3)
    (hj : 0 < p j) (hjk : p j < p k) (hki : p k < p i) :
    let x := v i-v k
    let y := v k-v j
    min12A x y = p i ∧ min12B x y = p k ∧ min12C x y = p j ∧ p i+p k+p j = 1 := by
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hij : i ≠ j := fun e => (hjk.trans hki).ne (congrArg p e.symm)
  have hik : i ≠ k := fun e => hki.ne (congrArg p e.symm)
  have hjk' : j ≠ k := fun e => hjk.ne (congrArg p e)
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [min12A,← tri8_mass_eval,show v i-v k+(v k-v j)=v i-v j by ring,
      ← tri8_mass hn hi hk hj hik hij hjk'.symm,← hs.mass i hi]
  · rw [min12B,← tri8_mass_eval,neg_sub,
      ← tri8_mass hn hk hi hj hik.symm hjk'.symm hij,← hs.mass k hk]
  · rw [min12C,← tri8_mass_eval,show -(v i-v k+(v k-v j))=v j-v i by ring,neg_sub,
      ← tri8_mass hn hj hi hk hij.symm hjk' hik,← hs.mass j hj]
  have hz := sum_positiveSupport hs.law
  rw [tri8_support hn hi hk hj hik hij hjk'.symm] at hz
  simpa [hik,hij,hjk'.symm,add_assoc] using hz

set_option maxHeartbeats 900000 in
theorem gaussian_min12_region (ha : 1 < α) (hu : α ≤ 1.25)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p)
    (h3 : 2 < (positiveMasses p).card) :
    (positiveSupport p).card = 3 ∧
      ∃ x y, Min12Region x y ∧
        (α ≤ 1.1 → log (min12B x y/min12C x y) < 4.5) ∧
        (21/4 ≤ log (min12B x y/min12C x y) →
          h ∈ Ioo (log 2+0.00001) (log 2+0.017)) ∧
        Min12Necessary (min12A x y) (min12B x y) (min12C x y) x y (α-1) ∧
        ¬Min12Pass x y := by
  obtain ⟨v,hs⟩ := curve10_face_solution ha hp he hm
  obtain ⟨i,j,k,hj,hjk,hki,hmid⟩ :=
    (hs.full10_min_shape ha (hs.full10_window quad10_closed) hm).labels h3
  obtain ⟨_,hn,hp',hx',_⟩ := hs.inter11_regular_triad ha hu hj hjk hki hmid hm
  have htop := (hs.curve10_final_variation quad10_closed ha hj hjk hki hmid hm).1
  obtain ⟨hspan,hq,hz,hhigh⟩ := hs.anchor11_domain ha hu hj hjk hki hmid hm
  obtain ⟨h1,h2,h3',hsum⟩ := hs.min12_labels hn hj hjk hki
  have hx := hs.ordered ha (hj.trans hjk) hki
  have hy := hs.ordered ha hj hjk
  have hh := hs.min12_necessary ha (by linarith only [hu]) hn hj hjk hki hm
  refine ⟨hn,v i-v k,v k-v j,?_⟩
  unfold Min12Region Min12Pass
  dsimp only
  rw [h1,h2,h3']
  refine ⟨⟨sub_pos.mpr hx,by linarith only [htop,hx'],sub_pos.mpr hy,
    by linarith only [hspan,htop],hz,hjk,hki,hsum,hp',hq,fun h => (hhigh h).2⟩,
    fun hb => hs.inter11_four_half ha hb hj hjk hki hmid hm,fun h => (hhigh h).1,hh,?_⟩
  rintro ⟨d,hd,hs',hh'⟩
  exact hh'.not_le (hh.2 d hd hs')

end Selection
