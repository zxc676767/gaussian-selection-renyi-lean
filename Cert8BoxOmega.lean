import Cert8Fast
import Cert8Box

/-! A single Horner evaluation contains the whole input interval.
Clipping makes this statement valid for arbitrary boxes, including
one-sided overhangs at either endpoint. -/
namespace Selection

def cert8Clip (a : Cert8Box) : ℤ :=
  max (-23*(cert8DenX:ℤ)) (min (23*(cert8DenX:ℤ)) a.1)
def cert8Radius (a : Cert8Box) : ℤ :=
  max (cert8Clip a-a.1) (a.2-cert8Clip a) + 10^34
def cert8BoxOmega (a : Cert8Box) : Cert8Box :=
  let z := cert8OmegaInt (cert8Clip a)/(10^25)
  (z-cert8Radius a,z+1+cert8Radius a)

theorem cert8_clip (a : Cert8Box) :
    |cert8Clip a| ≤ 23*(cert8DenX:ℤ) := by
  have hd : (0:ℤ) ≤ cert8DenX := Int.ofNat_nonneg _
  rw [cert8Clip,abs_le,← neg_mul]
  exact ⟨le_max_left ..,max_le (by linarith only [hd]) (min_le_left ..)⟩

theorem cert8_angular_error {x : ℝ} {a : Cert8Box} (ha : Cert8In a x) :
    |x*cert8DenX-cert8Clip a| + 10^34 ≤ (cert8Radius a:ℝ) := by
  rw [cert8Radius,Int.cast_add,Int.cast_max,Int.cast_sub,Int.cast_sub]
  push_cast
  apply add_le_add _ (by norm_num)
  rw [abs_le]
  exact ⟨by linarith only [ha.1,le_max_left ((cert8Clip a:ℝ)-a.1) ((a.2:ℝ)-cert8Clip a)],
    by linarith only [ha.2,le_max_right ((cert8Clip a:ℝ)-a.1) ((a.2:ℝ)-cert8Clip a)]⟩

theorem Cert8In.omega {a : Cert8Box} {x : ℝ} (ha : Cert8In a x) :
    Cert8In (cert8BoxOmega a) (gaussianOmega x) := by
  let z := cert8OmegaInt (cert8Clip a)
  have hd := cert8_denpos
  have he := mul_le_mul_of_nonneg_right (cert8_omega_near (cert8_clip a) x) hd.le
  have hm (u : ℝ) : |u| * (cert8DenX:ℝ) = |u*cert8DenX| := by rw [abs_mul,abs_of_pos hd]
  change |gaussianOmega x-(z:ℝ)/cert8Scale| * (cert8DenX:ℝ) ≤ _ at he
  rw [hm,add_mul,hm,sub_mul,sub_mul,div_mul_cancel₀ _ hd.ne',
    show (z:ℝ)/cert8Scale*cert8DenX = z/(10:ℝ)^25 by
      norm_num [cert8Scale,cert8DenX];ring,
    show (1:ℝ)/10^66*cert8DenX = 10^34 by norm_num [cert8DenX]] at he
  have hr := abs_le.mp (he.trans (cert8_angular_error ha))
  have hq := cert8_div_mod z (10^25) (by norm_num)
  norm_num at hq
  have h0 : (↑(z/10^25:ℤ):ℝ) ≤ z/(10:ℝ)^25 := by
    rw [le_div_iff₀ (by norm_num)]
    norm_num
    exact hq.1
  have h1 : (z:ℝ)/10^25 ≤ (↑(z/10^25:ℤ):ℝ)+1 := by
    rw [div_le_iff₀ (by norm_num)]
    norm_num
    exact hq.2
  change (↑(z/10^25-cert8Radius a:ℤ):ℝ) ≤ _ ∧ _ ≤ (↑(z/10^25+1+cert8Radius a:ℤ):ℝ)
  rw [Int.cast_sub,Int.cast_add,Int.cast_add,Int.cast_one]
  constructor <;> linarith only [h0,h1,hr]

end Selection
