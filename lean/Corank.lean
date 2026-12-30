import Std

namespace L3.Pole
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

/-- Common coordinate denominator. Every generated division used to form a cut
is checked, including the trisections. Areas are in units 1/(2 W²). -/
def W : Nat := 8813245288111397653047809357524979652089358511415833863219230397890667415415801163121433193776704608000

def distances : List Nat := [13,24,86,99,11,73,86,62,75,13,16]
def denominators (a : Nat) := List.range' 1 (2*a)
def multiples (a : Nat) := (denominators a).map fun j => a*W/j
def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::insert x ys

def merge : Nat → List Nat → List Nat → List Nat
  | 0, a, b => a ++ b
  | _+1, [], b => b
  | _+1, a, [] => a
  | n+1, x::xs, y::ys =>
    if x = y then x :: merge n xs ys
    else if x < y then x :: merge n xs (y::ys)
    else y :: merge n (x::xs) ys

def sort : Nat → List Nat → List Nat
  | 0, xs => xs
  | k+1, xs =>
    let n := xs.length
    if n < 2 then xs else
      merge n (sort k (xs.take (n/2))) (sort k (xs.drop (n/2)))

def cuts (n : Nat) : List Nat :=
  let base := (distances.flatMap multiples).filter (fun t => 2*t ≤ 99*W)
  let extra := [W/2,99*W/2,38*W,43*W,35*W,77*W/2]
  sort 12 (base ++ extra ++ (List.range' 1 n).map (· * W))

def highCuts := 99*W/2 :: (List.range' 50 50).map (· * W)

theorem grid : W % 6 = 0 ∧ (distances.all fun a =>
    (denominators a).all fun j => a*W % j == 0) = true := by decide +kernel

theorem partitions : (cuts 49).length = 883 ∧ (cuts 1).length = 854 ∧
    highCuts.length = 51 := by decide +kernel

/-- The five residue strips, retaining the dimension term +1. -/
def ceilAt (x y m : Nat) := m*W/x + if y < m*W%x then 1 else 0
def strips (x : Nat) : List (Nat × Nat) :=
  let t := ([13,24,86,99].map fun m => m*W%x).foldr insert []
  ((0::t).zip (t ++ [x])).map fun (y,z) =>
    let d := 2*ceilAt x y 99 + 1 + ceilAt x y 13 + W/x -
      (ceilAt x y 24 + 2*ceilAt x y 86 + (8*W+x/2)/x + 8*W/x)
    (z-y,d)

def old (x : Nat) : Nat :=
  min x (min (86*W-x) (24*W)) - (max (13*W) (99*W-2*x) + W)

def gains (x : Nat) : List Int :=
  let s := [8*W%x,(8*W+x/2)%x,x/2].foldr insert []
  let t := strips x
  0 :: (old x : Int) :: ([0,1,2,3].map fun i =>
    (((t.map fun (w,d) => w*(d-i)).sum : Nat) : Int) - ((s.take (3-i)).sum : Int))

/-- Negate the high loss to use the same upper envelope routine. -/
def high (x : Nat) : List Int :=
  let j := 99*W-x
  let k := 86*W-x
  let b := min (24*W) k - 13*W
  let r := k + (j-13*W) - b
  let s := b + (min (13*W) j - k)
  ([(144*W),72*W+r,2*r+s] : List Nat).map fun (t : Nat) => -(t:Int)

abbrev Line := Int × Int

def best (a b : Line) : Line :=
  if a.1 > b.1 ∨ (a.1 = b.1 ∧ a.2 ≥ b.2) then a else b

/-- Select the two endpoint winners. At their intersection require every
line to lie below them. This verifies the whole affine envelope, including
ties. The loss from the endpoint trapezoid is the central triangle. -/
def envelope (w : Nat) (ls : List Line) : Option Int :=
  match ls with
  | [] => none
  | l::ll =>
    let (a,b) := ll.foldl best l
    let (d,c) := (ll.map Prod.swap).foldl best l.swap
    let p := a-c
    let q := d-b
    if p < 0 ∨ q < 0 then none
    else if p = 0 ∨ q = 0 then some (w*(a+d))
    else if ls.all (fun (r,s) => decide (q*r+p*s ≤ q*a+p*b)) &&
        ((w:Int)*p*q % (p+q) == 0) then
      some (w*(a+d) - (w:Int)*p*q/(p+q))
    else none

def area (f : Nat → List Int) (u v : Nat) : Option Int :=
  if u < v ∧ (v-u)%6 = 0 ∧ u%2 = 0 then
    let x := f ((2*u+v)/3)
    let y := f ((u+2*v)/3)
    if x.length = y.length then
      envelope (v-u) (x.zipWith (fun a b => (2*a-b,2*b-a)) y)
    else none
  else none

def integrate (f : Nat → List Int) (xs : List Nat) : Option Int :=
  (xs.zip xs.tail).foldr (fun (u,v) acc => do return (← area f u v) + (← acc)) (some 0)

def units : Int := 2*(W:Int)*W
def num : Nat := 29219373094602455322477975028200595240708777471449172382329757
def den : Nat := 229116351797473830210487224694329048942804339871127138960400
def saving : Rat := (num:Rat)/den

theorem saving_exact : integrate gains (cuts 49) = some (units*num/den) ∧
    units*num % den = 0 := by decide +kernel

theorem saving_compact : integrate gains (cuts 1) = some (units*num/den) := by decide +kernel

theorem old_exact : integrate (fun x => [↑(old x)]) (cuts 49) = some (units*90) := by
  decide +kernel

theorem upper_exact : integrate high highCuts = some (-(units*10541/4)) ∧
    units % 4 = 0 := by decide +kernel

end L3.Pole

namespace L3.Pole
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

/-- The old gain is identically zero around 35. This extra subdivision
can also be omitted, leaving exactly 853 endpoints. -/
def cuts853 := (cuts 1).filter (· != 35*W)

theorem saving_853 : cuts853.length = 853 ∧
    integrate gains cuts853 = some (units*num/den) := by decide +kernel

/-- A competing line bounded at the left endpoint and at the crossing
is bounded throughout the left part. Swap the two coordinates for the right. -/
theorem dominates (a b r z p q s t : Int) (hp : 0 < p) (ht : 0 ≤ t)
    (left : r ≤ a) (atCross : q*r+p*z ≤ q*a+p*b) (side : q*t ≤ p*s) :
    s*r+t*z ≤ s*a+t*b := by
  have h := Int.mul_le_mul_of_nonneg_left atCross ht
  have u := Int.mul_le_mul_of_nonneg_left left (show 0 ≤ p*s-q*t by omega)
  apply Int.not_lt.mp
  intro hv
  have := Int.mul_lt_mul_of_pos_left (show s*a+t*b < s*r+t*z by omega) hp
  grind

/-- For left winner (a,b) and right winner (c,d), crossing weights
(q,p) give equal heights. The two trapezoids have the area used by
envelope after clearing (p+q)² and omitting the common width/2. -/
theorem crossing_area (a b c d : Int) :
    let p := a-c
    let q := d-b
    q*a+p*b = q*c+p*d ∧
    p*((p+q)*a+q*a+p*b) + q*((p+q)*d+q*c+p*d) =
      (p+q)*((p+q)*(a+d)-p*q) := by
  dsimp only
  grind

theorem trisection (a b : Int) :
    2*(2*a+b)-(a+2*b) = 3*a ∧ 2*(a+2*b)-(2*a+b) = 3*b := by omega

def readArea (v : Int) : Rat := (v:Rat)/(units:Rat)
def jointArea := (integrate gains (cuts 49)).map readArea
def highArea := (integrate high highCuts).map (fun v => -readArea v)

theorem areas : jointArea = some saving ∧ highArea = some (10541/4) := by
  unfold jointArea highArea
  rw [saving_exact.1, upper_exact.1]
  decide +kernel

end L3.Pole
