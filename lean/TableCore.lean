import Std

namespace L3.Table
def T : Nat := 262144
def U : Nat := 1000000000000000

/-- Exactly the integer loop in init(), with p in units of 1/U. -/
def loop (a p j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2*p/j + loop a (p*a/U*a/U) (j+2) n
def tb (i : Nat) : Nat :=
  let a := i*U/(2*T+i)
  loop a a 1 20

/-- Common multiple of the odd denominators through 39. -/
def M : Nat := 319830986772877770815625
def scaled (x y : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => scaled x y n * y * y + (2*M/(2*n+1))*x^(2*n+1)

def check (i : Nat) : Bool :=
  let y := 2*T+i
  let s := scaled i y 20 * y * y
  let d := M*y^41
  decide (tb i * d ≤ U*s) && decide (U*(s+3*M*i^41) ≤ (tb i+16)*d)

def batch (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => check (start+n) && batch start n

set_option maxRecDepth 8192
set_option maxHeartbeats 50000000

theorem batch_sound (a n i : Nat) (h : batch a n = true) (lo : a ≤ i) (hi : i < a+n) :
    check i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [batch, Bool.and_eq_true] at h
    by_cases he : i = a+n
    · exact he.symm ▸ h.1
    exact ih h.2 (by omega)

end L3.Table
