import Corank

namespace L3
set_option maxHeartbeats 4000000

def n₀ : Nat := 72
def b₀ : Nat := 13
def q₀ : Nat := 1
def g₀ : Nat := 5
def h₀ : Nat := 8
def L₀ := n₀+b₀+q₀
def C₀ := L₀+g₀
def H₀ := C₀+h₀
def A₀ := b₀+q₀+2*g₀
def degree₀ := n₀-g₀

theorem design : (n₀,b₀,q₀,g₀,h₀) = (72,13,1,5,8) ∧
    (degree₀,L₀,C₀,H₀,A₀,H₀-b₀) = (67,86,91,99,24,86) ∧
    2*C₀-A₀-L₀ = n₀ := by decide

def upperLoss : Rat := 10541/4
def poleBudget : Option Rat := do
  let high ← Pole.highArea
  let gain ← Pole.jointArea
  return 72*99 + high - gain

theorem integration_success : poleBudget = some (72*99 + upperLoss - Pole.saving) := by
  unfold poleBudget
  rw [Pole.areas.1, Pole.areas.2]
  rfl

def finiteLoss : Rat := poleBudget.get (by rw [integration_success]; rfl)

theorem finite_value : finiteLoss = 72*99 + upperLoss - Pole.saving := by
  unfold finiteLoss
  exact Option.get_of_eq_some _ integration_success

def budget : Rat := 9635719281/1000000

theorem corank_gain :
    let extra := Pole.saving - 90
    Pole.saving = 90 + extra ∧
    375307190664/10000000000 < extra ∧ extra < 375307190665/10000000000 := by
  decide +kernel

theorem integral_exact :
    finiteLoss = 2207700848592083917480061421468707491850125693775332867072795543 /
      229116351797473830210487224694329048942804339871127138960400 ∧
    budget - 1/1000000 < finiteLoss ∧ finiteLoss < budget := by
  rw [finite_value]
  decide +kernel

/-- Tie both recorded integrals to their rational values in the budget. -/
theorem integral_certificate :
    Pole.integrate Pole.gains (Pole.cuts 49) = some (Pole.units*Pole.num/Pole.den) ∧
    Pole.units*Pole.num % Pole.den = 0 ∧
    Pole.integrate Pole.high Pole.highCuts = some (-(Pole.units*10541/4)) ∧
    Pole.units % 4 = 0 ∧ finiteLoss < budget :=
  ⟨Pole.saving_exact.1, Pole.saving_exact.2, Pole.upper_exact.1,
    Pole.upper_exact.2, integral_exact.2.2⟩

/-- Homogeneous form of (4) and (6). x = p/N, all outputs multiplied by N.
The asymptotic envelope uses H, not H+1. -/
def shear (x N : Int) : Int :=
  let J := 99*N-x
  let K := 86*N-x
  let B := max 0 (min (24*N) K - 13*N)
  let R := max 0 K + max 0 (J - 13*N) - B
  let S := B + max 0 (min (13*N) J - max 0 K)
  if 2*x ≤ 99*N then
    144*N - max 0 (min x (min K (24*N)) - max (13*N) (99*N-2*x) - N)
  else min (144*N) (min (72*N+R) (2*R+S))

def segments (x N : Int) : Int :=
  if x ≤ 38*N then 144*N else if x ≤ 43*N then 220*N-2*x
  else if 2*x ≤ 99*N then 134*N else if x ≤ 50*N then 233*N-2*x
  else if x ≤ 62*N then 333*N-4*x else if x ≤ 86*N then 271*N-3*x else 99*N-x

theorem shear_formula (x N : Int) (hn : 0 < N) (hx : 0 ≤ x) (hu : x ≤ 99*N) :
    shear x N = segments x N := by
  unfold shear segments
  dsimp only
  split <;> omega

theorem ramified (m N : Nat) (h : m ≤ 86*N) : m*(86*N-m) ≤ 1849*N*N := by
  have h1 : (m:Int)*(86*N-m) ≤ 1849*N*N := by
    by_cases h2 : (m:Int) ≤ 43*N
    · have t := Int.mul_nonneg (show 0 ≤ 43*(N:Int)-m by omega) (show 0 ≤ 43*(N:Int)-m by omega)
      grind
    · have t := Int.mul_nonneg (show 0 ≤ (m:Int)-43*N by omega) (show 0 ≤ (m:Int)-43*N by omega)
      grind
  apply Int.ofNat_le.mp
  simp only [Int.natCast_mul, Int.ofNat_sub h]
  exact h1

theorem ramified_sharp (N : Nat) :
    43*N*(86*N-43*N) = 1849*N*N ∧ (99*N-13*N)^2/4 = 1849*N*N := by
  rw [show 86*N-43*N = 43*N by omega, show 99*N-13*N = 86*N by omega,
      show (86*N)^2 = 1849*N*N*4 by grind]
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
theorem log3_bound : ∃ q : Rat, q < 1098612289/1000000000 ∧ ∀ n, log3Sum n ≤ q := by
  refine ⟨log3Upper 18, by decide +kernel, ?_⟩
  intro n
  by_cases h : n < 18
  · exact (show ∀ i : Fin 18, log3Sum i.val ≤ log3Upper 18 by decide +kernel) ⟨n,h⟩
  have aux : ∀ k, log3Upper (18+k) ≤ log3Upper 18 := by
    intro k
    induction k with
    | zero => exact Rat.le_refl
    | succ k ih => exact Rat.le_trans (log3_step _) ih
  have b := aux (n-18)
  rw [show 18+(n-18) = n by omega] at b
  have pos : ∀ k : Nat, 0 ≤ (1/4 : Rat)^k := by
    intro k
    induction k with
    | zero => decide +kernel
    | succ k ih => rw [Rat.pow_succ]; exact Rat.mul_nonneg ih (by decide +kernel)
  have t := pos n
  unfold log3Upper at b ⊢
  grind

def decay : Rat := 1416490763328 / 100000000
def radius : Rat := 34589160 / 100000
def eta : Rat := decay - (budget + 1849 * (1098612289 / 1000000000))
def target : Rat := 9277859 / 1000000

theorem numerical : 0 < eta ∧ 67 * radius / eta < target := by decide +kernel
end L3

namespace L3

/-- Integer version of the two branches, keeping H+1. -/
def discrete (p N : Int) : Int :=
  let J := 99*N+1-p
  let K := 86*N-p
  let B := max 0 (min (24*N) K - 13*N)
  let R := max 0 K + max 0 (J - 13*N) - B
  let S := B + max 0 (min (13*N) J - max 0 K)
  if 2*p ≤ 99*N+1 then
    144*N - max 0 (min p (min K (24*N)) - max (13*N) (99*N+1-2*p) - N)
  else min (144*N) (min (72*N+R) (2*R+S))

set_option maxHeartbeats 4000000
theorem rounding (p N : Int) (hn : 0 < N) (hp : 0 < p) (hu : p ≤ 99*N) :
    segments p N ≤ discrete p N ∧ discrete p N ≤ segments p N + 2 := by
  unfold segments discrete
  dsimp only
  split <;> split <;> omega

theorem pair_range (N p l : Int) (hn : 0 < N) (hp : 0 < p)
    (hl : max (13*N) (99*N+1-2*p) ≤ l)
    (hu : l < min p (min (86*N-p) (24*N))) :
    13*N ≤ l ∧ l < p ∧ p ≤ p+l ∧ p+l < 86*N ∧ l ≤ 24*N ∧
    99*N+1-2*p ≤ l := by omega

theorem omitted_columns (n q improved retained : Int) (_hq : 0 ≤ q)
    (hr : 0 ≤ retained) (ho : improved-retained ≤ q) :
    2*n-retained ≤ 2*n-max 0 (improved-q) := by omega

theorem large_partition (p N : Int) (_hn : 0 < N) (hp : 99*N+1 < 2*p)
    (hu : p ≤ 99*N) :
    let J := 99*N+1-p
    let K := 86*N-p
    let B := max 0 (min (24*N) K-13*N)
    let low := max 0 (J-13*N)
    let high := max 0 K
    let mid := min p (86*N)-max (13*N) J
    let missed := max 0 (min (13*N) J-high)
    13*N < p ∧ J ≤ p ∧ 0 ≤ mid ∧ low+mid+high = 73*N ∧
    B ≤ low ∧ B ≤ high ∧ missed ≤ mid ∧
    (high+low-B)+(B+missed) ≤ 73*N := by
  dsimp only
  omega

/-- A residue needed in (5) either has a retained low or high
representative or belongs to the exceptional interval. -/
theorem representatives (p N l : Int) (_hn : 0 < N) (hp : 99*N+1 < 2*p)
    (hl : 0 ≤ l) (hu : l < 99*N+1-p) :
    (13*N ≤ l ∧ l < p ∧ l < 86*N) ∨
    (l < 13*N ∧ l ≤ 24*N ∧ p+l < 86*N) ∨
    (max 0 (86*N-p) ≤ l ∧ l < min (13*N) (99*N+1-p)) := by omega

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
