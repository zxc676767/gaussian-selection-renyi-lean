import Cert8BoxPhi
import Cert8Moments

noncomputable section
namespace Selection

def arc10BoxR (a : Cert8Box) : Cert8Box :=
  let l := cert8BoxL a
  let v := cert8BoxSub (cert8BoxConst 1) (cert8BoxMul l (cert8BoxOmega a))
  cert8BoxSub (cert8BoxPow l 3) (cert8BoxMul (cert8BoxMul (cert8BoxConst 3) l) v) +
    cert8BoxMul (cert8BoxOmega a) (cert8BoxQ a)

def arc10BoxJ (P H K T : Cert8Box) : Cert8Box :=
  let L := P+H+cert8BoxMul (cert8BoxConst 2) K
  let B := cert8BoxMul (cert8BoxPow (H+K) 2+cert8BoxMul P L) (cert8BoxRat 1 8)
  let C := cert8BoxMul (cert8BoxMul (cert8BoxMul P H) L) (cert8BoxRat 1 8)
  (arc10BoxR T+cert8BoxSub 0 C+cert8BoxMul B (cert8BoxL T))+
    cert8BoxMul (cert8BoxSub 0 K) (cert8BoxQ T)

def arc10Unit (n : ℤ) := cert8BoxRat n 1000

def quad10BZ (a : Cert8Box) (i : ℕ) :=
  a + cert8BoxMul (cert8BoxSub (cert8BoxConst 12) a) (cert8BoxRat i 16)
def quad10BW (a : Cert8Box) (i : ℕ) (j : Fin 64) :=
  cert8BoxMul (cert8BoxMul (cert8BoxSub (quad10BZ a (i+1)) (quad10BZ a i))
    (cert8BoxRat 1 2)) (cert8W j)
def quad10BX (a : Cert8Box) (i : ℕ) (j : Fin 64) :=
  cert8BoxMul (cert8BoxMul (cert8BoxSub (quad10BZ a (i+1)) (quad10BZ a i))
    (cert8BoxRat 1 2)) (cert8X j) +
  cert8BoxMul (quad10BZ a (i+1) + quad10BZ a i) (cert8BoxRat 1 2)

def quad10BoxFun (x : Cert8Box) (G : Cert8Box → Cert8Box) (T : Cert8Box) :=
  cert8BoxMul (cert8BoxMul (cert8BoxOmega T) (cert8BoxPhi (cert8BoxSub T x))) (G T)

def quad10Term (x a : Cert8Box) (G : Cert8Box → Cert8Box) (i : ℕ) (j : Fin 64) :=
  cert8BoxMul (quad10BW a i j) (quad10BoxFun x G (quad10BX a i j))

def quad10Group (x a : Cert8Box) (G : Cert8Box → Cert8Box) (i : ℕ) : ℕ → Cert8Box
  | 0 => 0
  | n+1 => quad10Group x a G i n + quad10Term x a G i ⟨n%64,by omega⟩

def quad10Total (x a : Cert8Box) (G : Cert8Box → Cert8Box) : ℕ → Cert8Box
  | 0 => 0
  | n+1 => quad10Total x a G n + quad10Group x a G n 64

end Selection
