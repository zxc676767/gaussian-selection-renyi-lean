import Bound11High
import Bound11Ray
import Bound11Stationary
import Slide11Closed
import Slide11Four
import Step11Closed

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open SharpGap
variable {n : ℕ} {p v : Fin n → ℝ} {i j k l : Fin n} {β z α h : ℝ}

/-- Four specified labels suffice. The remaining offsets are unrestricted. -/
theorem lemma194 (hp : Law p) (hb : 0.23 ≤ β)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k) (hl : 0 < p l)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hij' : v j ≤ v i) (hjk' : v k ≤ v j) (hkl' : v l ≤ v k)
    (hz : z ≤ (2*v i+2*v j+v k+v l)/6) :
    let Y := fun x => gaussianJ p v x ^ β
    StrictMonoOn (fun t => deriv Y (z+t) / (1-0.091*t^2/2)) (Icc (-3:ℝ) 3) ∧
    ∀ a b c : ℝ, z-3 ≤ c → a ≤ z+3 → c ≤ b → b ≤ a → c < a → (a+b+c)/3 ≤ z →
      0 < divided Y a b - divided Y b c :=
  slide11_ratio_four slide11_closed hp hb hi hj hk hl hij hik hil hjk hjl hkl
    (by linarith only [hz]) (by linarith only [hz,hij',hjk',hkl'])

theorem gaussian_bound11_threshold (ha : 1 < α) :
    (Bound11Bottom α ↔ triadOrder ≤ α) ∧ (Bound11Top α ↔ triadOrder ≤ α) :=
  bound11_exact slide11_closed sharp10_closed ha

theorem PriceSolution.gaussian_bound11_two (hs : PriceSolution α h p v)
    (ht : triadOrder ≤ α) : (positiveMasses p).card ≤ 2 :=
  hs.bound11_two_high slide11_closed sharp10_closed ht

theorem gaussian_bound11_center_strict {x : ℝ} (hx : x ∈ Icc (-2.35:ℝ) (32/15)) :
    0 < sharp10F x ↔ x ≠ 0 := by
  constructor
  · exact fun h he => (ne_of_gt h) ((congrArg sharp10F he).trans sharp10F_zero)
  exact fun h => lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero h) (by norm_num))
    (sharp10_closed_uniform hx)

theorem gaussian_bound11_outside_zero :
    ∃ x ∈ Ioo (-8:ℝ) (-2.35), sharp10F x = 0 :=
  bound11_outside_zero sharp10_matches

theorem gaussian_bound11_secant (hp : Law p) (ht : triadOrder ≤ α)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : v j ≤ v i) (h2 : v k ≤ v j) (h3 : v k < v i)
    (hb : ∀ l, 0 < p l → v k ≤ v l) :
    0 < divided (scorePower p v α) (v i) (v j) - divided (scorePower p v α) (v j) (v k) :=
  slide11_rank_secant hp (by linarith only [ht,triad_interval.1]) slide11_closed hi hj hk
    hij hik hjk h1 h2 h3 hb (fun _ => ⟨triadOrder,by linarith only [triad_interval.1],ht,sharp10_closed⟩)

variable [NeZero n]

theorem gaussian_bound11_faces (ht : triadOrder ≤ α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p ∨
      IsLocalMaxOn gaussianWidth (full10Face α h p) p) :
    (positiveMasses p).card ≤ 2 :=
  bound11_face_high slide11_closed sharp10_closed ht hp he hm

theorem gaussian_bound11_extrema (ht : triadOrder ≤ α) (hp : Law p) (he : entropy α p = h) :
    (IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} p ↔ smallEnd p) ∧
    (0 < h → (IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} p ↔
      (∀ i, 0 < p i) ∧ rankUpper p)) :=
  bound11_high slide11_closed sharp10_closed ht hp he

theorem gaussian_bound11_P (ht : triadOrder ≤ α) (hh : h ∈ Icc 0 (log n)) :
    ∃ P : Fin n → ℝ, Law P ∧ entropy α P = h ∧ Antitone P ∧
      (positiveSupport P).card = ⌈exp h⌉₊ ∧
      (TwoPattern P ⌈exp h⌉₊ 0 ∨ TwoPattern P (⌈exp h⌉₊-1) 1) ∧
      IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} P ∧
      ∀ q : Fin n → ℝ,
        (Law q ∧ entropy α q = h ∧ IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q) ↔
          ∃ σ : Equiv.Perm (Fin n), q = P ∘ σ :=
  slide11_phase_min_P (by linarith only [ht,triad_interval.1]) slide11_closed
    (by linarith only [ht,triad_interval.1])
    ⟨triadOrder,by linarith only [triad_interval.1],ht,sharp10_closed⟩ hh

theorem gaussian_bound11_Q (ht : triadOrder ≤ α) (hh : 0 < h) (hu : h < log n) :
    ∃ Q ∈ fullList n α h, TwoPattern Q 1 (n-1) ∧
      ∀ p : Fin n → ℝ,
        (Law p ∧ entropy α p = h ∧ IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} p) ↔
          ∃ σ : Equiv.Perm (Fin n), p = Q ∘ σ :=
  slide11_phase_max_Q (by linarith only [ht,triad_interval.1]) hh hu slide11_closed
    (by linarith only [ht,triad_interval.1])
    (fun _ => ⟨triadOrder,by linarith only [triad_interval.1],ht,sharp10_closed⟩)

end Selection
