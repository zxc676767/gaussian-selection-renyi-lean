import Disk12Bound

noncomputable section
namespace Selection
open Metric Complex

/-- For this layer g denotes the opposite edge. The factor d includes
the determinant of the grounded Hessian. -/
def disk12HT (x y : ℂ) (a : Disk12Data) (u h : ℂ) (i : Fin 3) :=
  h^2 * (a.g i*(disk12B x y a + disk12C x y a * u) - disk12W x y * a.d i)

def disk12HN (x y : ℂ) (a : Disk12Data) :=
  disk12HT x y a x y 0 + disk12HT x y a (-x) (-(x+y)) 1 +
  disk12HT x y a (-(2*y+x)) x 2

def disk12HG (x y s D : ℂ) (a : Disk12Data) : ℂ :=
  y^2*(a.g 0*(s+D*x)-a.d 0) + (-(x+y))^2*(a.g 1*(s+D*(-x))-a.d 1) +
  x^2*(a.g 2*(s+D*(-(2*y+x)))-a.d 2)

variable {x y : ℂ} {a : Disk12Data}

theorem disk12_h_clear {s D Z : ℂ}
    (hs : x*s = a.u 0-a.u 1) (hD : disk12W x y * D = disk12C x y a)
    (hZ : disk12W x y ^ 2 * Z = disk12HG x y s D a) :
    disk12W x y ^ 3 * Z = disk12HN x y a := by
  have hb : disk12B x y a = disk12W x y*s := by
    rw [disk12B,← hs,disk12W]
    ring
  rw [show disk12W x y ^ 3 * Z = disk12W x y * (disk12W x y ^ 2 * Z) by ring,hZ]
  unfold disk12HG disk12HN disk12HT
  rw [hb,← hD]
  ring

theorem disk12_ht_bound (hx : ‖x‖ ≤ 6) (hy : ‖y‖ ≤ 6) (ha : a.bounded)
    {u h : ℂ} (hu : ‖u‖ ≤ 18) (hh : ‖h‖ ≤ 12) (i : Fin 3) :
    ‖disk12HT x y a u h i‖ ≤ 17280000 := by
  have hm : ‖a.g i*(disk12B x y a + disk12C x y a * u) - disk12W x y * a.d i‖ ≤ 120000 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have hw := disk12_w_bound hx hy
    have hc := disk12_c_bound hx hy ha
    have hb := disk12_b_bound hx hy ha
    have hd := ha.2.2 i
    have hg := ha.2.1 i
    have hk : ‖disk12B x y a + disk12C x y a * u‖ ≤ 750 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      apply le_trans (b := (187.2 + 31.2*18 : ℝ))
      · gcongr
      · norm_num
    apply le_trans (b := (25*750+432*215 : ℝ))
    · gcongr
    · norm_num
  rw [disk12HT,norm_mul,norm_pow]
  apply le_trans (b := (12^2*120000 : ℝ))
  · gcongr
  · norm_num

theorem disk12_hn_bound (hx : ‖x‖ ≤ 6) (hy : ‖y‖ ≤ 6) (ha : a.bounded) :
    ‖disk12HN x y a‖ ≤ 51840000 := by
  have he : ‖x+y‖ ≤ 12 := by linarith only [norm_add_le x y,hx,hy]
  have hz : ‖-(2*y+x)‖ ≤ 18 := by
    rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_ofNat]
    linarith only [hx,hy]
  have hx' : ‖x‖ ≤ 18 := by linarith
  have hy' : ‖y‖ ≤ 12 := by linarith
  have a0 := disk12_ht_bound hx hy ha hx' hy' 0
  have a1 := disk12_ht_bound hx hy ha (show ‖-x‖ ≤ 18 by rwa [norm_neg])
    (show ‖-(x+y)‖ ≤ 12 by rwa [norm_neg]) 1
  have a2 := disk12_ht_bound hx hy ha hz (show ‖x‖ ≤ 12 by linarith) 2
  unfold disk12HN
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith only [a0,a1,a2]

theorem disk12_h_bound {Z : ℂ → ℂ}
    (hz : DiffContOnCl ℂ Z (ball 0 (1/4)))
    (ha : ∀ z : ℂ, ‖z‖ = 1/4 → ‖x+z‖ ≤ 6 ∧ ‖y+z‖ ≤ 6 ∧
       ∃ a : Disk12Data, a.bounded ∧
         disk12W (x+z) (y+z)^3 * Z z = disk12HN (x+z) (y+z) a) :
    ‖Z 0‖ ≤ 1698693120000 := by
  have hz' := disk12_vandermonde (x := x) (y := y) (M := 51840000)
    (by norm_num) hz 3 (fun z h => by
      obtain ⟨hx,hy,b,hb,hn⟩ := ha z h
      change ‖disk12W (x+z) (y+z) ^ 3 * Z z‖ ≤ _
      rw [hn]
      exact disk12_hn_bound hx hy hb)
  linarith only [hz']

end Selection
