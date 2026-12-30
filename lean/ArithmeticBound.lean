import Std

namespace L3
set_option maxHeartbeats 3000000

/-- Homogeneous form of (4) and (6). x = p/N, all outputs multiplied by N.
The asymptotic envelope uses H, not H+1. -/
def shear (x N : Int) : Int :=
  let J := 39*N-x
  let K := 34*N-x
  let B := max 0 (min (10*N) K - 5*N)
  let R := max 0 K + max 0 (J - 5*N) - B
  let S := B + max 0 (min (5*N) J - max 0 K)
  if 2*x ≤ 39*N then
    56*N - max 0 (min x (min K (10*N)) - max (5*N) (39*N-2*x) - N)
  else min (56*N) (min (28*N+R) (2*R+S))

def segments (x N : Int) : Int :=
  if x ≤ 15*N then 56*N else if x ≤ 17*N then 86*N-2*x
  else if 2*x ≤ 39*N then 52*N else if x ≤ 20*N then 91*N-2*x
  else if x ≤ 24*N then 131*N-4*x else if x ≤ 34*N then 107*N-3*x else 39*N-x

theorem shear_formula (x N : Int) (hn : 0 < N) (hx : 0 ≤ x) (hu : x ≤ 39*N) :
    shear x N = segments x N := by
  unfold shear segments
  dsimp only
  split <;> omega

/-- Endpoints are in halves. Each trapezoid has area
    (b-a)/2 * (f(a/2)+f(b/2))/2, with f(t/2)=shear(t,2)/2. -/
def area (a b : Int) : Rat :=
  ((b-a : Int) : Rat) * ((shear a 2 + shear b 2 : Int) : Rat) / 8

def lambdaOdd := area 0 30 + area 30 34 + area 34 39 + area 39 40 +
    area 40 48 + area 48 68 + area 68 78

theorem integral_exact : lambdaOdd = 5953 / 4 := by decide +kernel

theorem ramified (m N : Nat) (h : m ≤ 34*N) : m*(34*N-m) ≤ 289*N*N := by
  have h1 : (m:Int)*(34*N-m) ≤ 289*N*N := by
    by_cases h2 : (m:Int) ≤ 17*N
    · have t := Int.mul_nonneg (show 0 ≤ 17*(N:Int)-m by omega) (show 0 ≤ 17*(N:Int)-m by omega)
      grind
    · have t := Int.mul_nonneg (show 0 ≤ (m:Int)-17*N by omega) (show 0 ≤ (m:Int)-17*N by omega)
      grind
  apply Int.ofNat_le.mp
  simp only [Int.natCast_mul, Int.ofNat_sub h]
  exact h1

theorem ramified_sharp (N : Nat) :
    17*N*(34*N-17*N) = 289*N*N ∧ (39*N-5*N)^2/4 = 289*N*N := by
  rw [show 34*N-17*N = 17*N by omega, show 39*N-5*N = 34*N by omega,
      show (34*N)^2 = 289*N*N*4 by grind]
  rw [Nat.mul_div_cancel _ (by decide : 0 < 4)]
  grind

/-- Order the two distinct index sets independently. At rank k from zero
the descending row is at most H-k and the ascending column at least b+k. -/
def cost (i j : Nat → Int) : Nat → Int
  | 0 => 0
  | m+1 => cost i j m + i m - j m - 1

theorem distinct_cost (i j : Nat → Int) (H b : Int) (m : Nat)
    (hi : ∀ k < m, i k ≤ H-k) (hj : ∀ k < m, b+k ≤ j k) :
    cost i j m ≤ m*(H-b-m) := by
  induction m with
  | zero => simp [cost]
  | succ m ih =>
    have u := ih (fun k h => hi k (by omega)) (fun k h => hj k (by omega))
    have v := hi m (by omega)
    have w := hj m (by omega)
    rw [cost, Int.natCast_succ]
    grind

/-- Euclidean digit identities in (3), with i+d=pI+r and j=pJ+r. -/
theorem digit (p i j d I J r : Int) (_hp : 0 < p) (hd : 0 ≤ d) (hd' : d < p)
    (_hr : 0 ≤ r) (_hr' : r < p) (hi : i+d = p*I+r) (hj : j = p*J+r) :
    (0 ≤ p-1-d ∧ p-1-d < p) ∧
    i-j-1 = p*(I-J-1)+(p-1-d) ∧ j-i = p*(J-I)+d ∧
    (∀ l m : Int, j-l = p*m → i-1-l = p*(I-J+m-1)+(p-1-d)) := by
  grind

theorem digit_ranges (p H l v : Int) (hp : 0 < p) (hl : H+1-2*p ≤ l)
    (_h : 0 ≤ l) (_hv : 0 ≤ v) :
    (p*v+l ≤ H+p-1 → v ≤ 2) ∧ (p*v+l ≤ H → v ≤ 1) := by
  constructor
  · intro he
    by_cases ht : v ≤ 2
    · exact ht
    have := Int.mul_le_mul_of_nonneg_left (show 3 ≤ v by omega) (by omega : 0 ≤ p)
    omega
  · intro he
    by_cases ht : v ≤ 1
    · exact ht
    have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ v by omega) (by omega : 0 ≤ p)
    omega

theorem central (p H i j l : Int) (hi : 0 ≤ i) (hi' : i ≤ H)
    (hj : H+1-p ≤ j) (hj' : j < p) :
    i-j-1 < p ∧ j-i < p ∧ (p ≤ i-1-l → l < H+1-p) := by omega

theorem shear_budget (n R S a b : Int) (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : a ≤ R) (hs : b ≤ S) (hn : a+b ≤ n) :
    2*a+b ≤ min (2*n) (min (n+R) (2*R+S)) := by omega

/-- Rational lower approximants for 2 atanh(1/2), i.e. log 3. -/
def log3Sum : Nat → Rat
  | 0 => 0
  | n+1 => log3Sum n + (1/4 : Rat)^n / (2*(n:Rat)+1)

def log3Upper (n : Nat) := log3Sum n + 4/3 * (1/4 : Rat)^n

theorem log3_step (n : Nat) : log3Upper (n+1) ≤ log3Upper n := by
  have h := Rat.natCast_nonneg (a := n)
  have hp : 0 ≤ (1/4 : Rat)^n := by
    induction n with
    | zero => decide +kernel
    | succ n ih => rw [Rat.pow_succ]; exact Rat.mul_nonneg (ih Rat.natCast_nonneg) (by decide +kernel)
  have t := Rat.mul_nonneg hp h
  have s : (1/4 : Rat)^n / (2*(n:Rat)+1) ≤ (1/4 : Rat)^n := by
    apply Rat.not_lt.mp
    intro u
    have := (Rat.lt_div_iff (show 0 < 2*(n:Rat)+1 by grind)).mp u
    grind
  unfold log3Upper
  rw [log3Sum, Rat.pow_succ]
  grind

/-- Strict upper bound on the cut, with uniform rational slack. -/
theorem log3_bound : ∃ q : Rat, q < 1098613/1000000 ∧ ∀ n, log3Sum n ≤ q := by
  refine ⟨log3Upper 13, by decide +kernel, ?_⟩
  intro n
  by_cases h : n < 13
  · exact (show ∀ i : Fin 13, log3Sum i.val ≤ log3Upper 13 by decide +kernel) ⟨n,h⟩
  have aux : ∀ k, log3Upper (13+k) ≤ log3Upper 13 := by
    intro k
    induction k with
    | zero => exact Rat.le_refl
    | succ k ih => exact Rat.le_trans (log3_step _) ih
  have b := aux (n-13)
  rw [show 13+(n-13) = n by omega] at b
  have pos : ∀ k : Nat, 0 ≤ (1/4 : Rat)^k := by
    intro k
    induction k with
    | zero => decide +kernel
    | succ k ih => rw [Rat.pow_succ]; exact Rat.mul_nonneg ih (by decide +kernel)
  have t := pos n
  unfold log3Upper at b ⊢
  grind

def decay : Rat := 219887046848 / 100000000
def radius : Rat := 154224 / 1000
def eta : Rat := decay - (lambdaOdd + 289 * (1098613 / 1000000))
def target : Rat := 1019997 / 100000

theorem numerical : 0 < eta ∧ 26 * radius / eta < target := by decide +kernel
end L3

namespace L3

/-- Integer version of the two branches, keeping H+1. -/
def discrete (p N : Int) : Int :=
  let J := 39*N+1-p
  let K := 34*N-p
  let B := max 0 (min (10*N) K - 5*N)
  let R := max 0 K + max 0 (J - 5*N) - B
  let S := B + max 0 (min (5*N) J - max 0 K)
  if 2*p ≤ 39*N+1 then
    56*N - max 0 (min p (min K (10*N)) - max (5*N) (39*N+1-2*p) - N)
  else min (56*N) (min (28*N+R) (2*R+S))

set_option maxHeartbeats 4000000
theorem rounding (p N : Int) (hn : 0 < N) (hp : 0 < p) (hu : p ≤ 39*N) :
    segments p N ≤ discrete p N ∧ discrete p N ≤ segments p N + 2 := by
  unfold segments discrete
  dsimp only
  split <;> split <;> omega

theorem pair_range (N p l : Int) (hn : 0 < N) (hp : 0 < p)
    (hl : max (5*N) (39*N+1-2*p) ≤ l)
    (hu : l < min p (min (34*N-p) (10*N))) :
    5*N ≤ l ∧ l < p ∧ p ≤ p+l ∧ p+l < 34*N ∧ l ≤ 10*N ∧
    39*N+1-2*p ≤ l := by omega

theorem omitted_columns (n q improved retained : Int) (_hq : 0 ≤ q)
    (hr : 0 ≤ retained) (ho : improved-retained ≤ q) :
    2*n-retained ≤ 2*n-max 0 (improved-q) := by omega

theorem large_partition (p N : Int) (_hn : 0 < N) (hp : 39*N+1 < 2*p)
    (hu : p ≤ 39*N) :
    let J := 39*N+1-p
    let K := 34*N-p
    let B := max 0 (min (10*N) K-5*N)
    let low := max 0 (J-5*N)
    let high := max 0 K
    let mid := min p (34*N)-max (5*N) J
    let missed := max 0 (min (5*N) J-high)
    5*N < p ∧ J ≤ p ∧ 0 ≤ mid ∧ low+mid+high = 29*N ∧
    B ≤ low ∧ B ≤ high ∧ missed ≤ mid ∧
    (high+low-B)+(B+missed) ≤ 29*N := by
  dsimp only
  omega

/-- A residue needed in (5) either has a retained low or high
representative or belongs to the exceptional interval. -/
theorem representatives (p N l : Int) (_hn : 0 < N) (hp : 39*N+1 < 2*p)
    (hl : 0 ≤ l) (hu : l < 39*N+1-p) :
    (5*N ≤ l ∧ l < p ∧ l < 34*N) ∨
    (l < 5*N ∧ l ≤ 10*N ∧ p+l < 34*N) ∨
    (max 0 (34*N-p) ≤ l ∧ l < min (5*N) (39*N+1-p)) := by omega

theorem diagonal_digit (p i j l m d I J r : Int) (hp : 0 < p)
    (hd : 0 ≤ d) (hd' : d < p) (hr : 0 ≤ r) (hr' : r < p)
    (hi : i+d = p*I+r) (hj : j = p*J+r) (hm : j-l = p*m) :
    (0 ≤ l ∧ l < min i j) ↔ (1 ≤ m ∧ m ≤ J ∧ 1 ≤ I-J+m) := by
  have eq := (digit p i j d I J r hp hd hd' hr hr' hi hj).2.2.2 l m hm
  have aux : ∀ a : Int, (a ≤ 0 → p*a ≤ 0) ∧ (1 ≤ a → p ≤ p*a) := by
    intro a
    constructor
    · intro h
      have := Int.mul_le_mul_of_nonneg_left h (by omega : 0 ≤ p)
      omega
    · intro h
      have := Int.mul_le_mul_of_nonneg_left h (by omega : 0 ≤ p)
      omega
  have h₀ := aux m
  have h₁ := aux (J-m)
  have h₂ := aux (I-J+m)
  rw [Int.mul_sub] at h₁
  have h₃ := aux (m-J)
  rw [Int.mul_sub] at h₃
  rw [Int.lt_min]
  rw [Int.mul_sub p (I-J+m) 1] at eq
  omega

end L3
