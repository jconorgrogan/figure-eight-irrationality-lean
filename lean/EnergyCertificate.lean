import Trial72
import ArithmeticBound
import LogTable

namespace L3.Table
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Rational partial sums of 2 atanh z. -/
def series (z : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => series z n + 2*z^(2*n+1) / ((2*n+1 : Nat):Rat)

theorem pow_ratio (x y : Rat) (hy : 0 < y) (n : Nat) :
    (x/y)^n * y^n = x^n := by
  have := Rat.div_mul_cancel (a := x) (show y ≠ 0 by grind)
  induction n with
  | zero => simp
  | succ n ih => simp only [Rat.pow_succ]; grind

theorem exact_term (n : Nat) (hn : n < 20) :
    (2*M/(2*n+1))*(2*n+1) = 2*M := by
  exact (show ∀ j : Fin 20, (2*M/(2*j.val+1))*(2*j.val+1) = 2*M by decide +kernel) ⟨n,hn⟩

theorem scaled_series (x y n : Nat) (hy : 0 < y) (hn : n ≤ 20) :
    (scaled x y n : Rat) * (y:Rat) =
      M * series ((x:Rat)/y) n * (y:Rat)^(2*n) := by
  have yp := Rat.natCast_pos.mpr hy
  induction n with
  | zero => simp [scaled, series]
  | succ n ih =>
    have prev := ih (by omega)
    have hx := pow_ratio x y yp (2*n+1)
    have hm := congrArg (fun t : Nat => (t:Rat)) (exact_term n (by omega))
    change ((2*M/(2*n+1)*(2*n+1) : Nat):Rat) = ((2*M : Nat):Rat) at hm
    rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_ofNat] at hm
    have hd := Rat.div_mul_cancel (a := 2*((x:Rat)/y)^(2*n+1))
      (show (((2*n+1:Nat):Rat)) ≠ 0 by rw [Ne, Rat.natCast_eq_zero_iff]; omega)
    have ht : ((2*M/(2*n+1):Nat):Rat) * (x:Rat)^(2*n+1) =
        (M:Rat) * (2*((x:Rat)/y)^(2*n+1) / ((2*n+1:Nat):Rat)) * (y:Rat)^(2*n+1) := by
      have t := congrArg (fun a : Rat => a * (2*((x:Rat)/y)^(2*n+1) / ((2*n+1:Nat):Rat)) * (y:Rat)^(2*n+1)) hm
      grind
    rw [scaled, series, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul,
      Rat.natCast_mul, Rat.natCast_pow, show 2*(n+1) = (2*n+1)+1 by omega,
      Rat.pow_succ _ (2*n+1)]
    rw [Rat.pow_succ (y:Rat) (2*n)] at ht ⊢
    grind

theorem tail_step (z : Rat) (hz : 0 ≤ z) (hu : 3*z ≤ 1) (n : Nat) :
    series z (n+1) + 3*z^(2*(n+1)+1) ≤ series z n + 3*z^(2*n+1) := by
  have p := Rat.pow_nonneg (n := 2*n+1) hz
  have h1 := Rat.mul_le_mul_of_nonneg_right hu hz
  have h2 := Rat.mul_le_mul_of_nonneg_left (show 3*z*z ≤ 1/3 by grind) p
  have hn := Rat.natCast_nonneg (a := 2*n)
  have d := Rat.mul_nonneg p hn
  have h3 : 2*z^(2*n+1) / ((2*n+1:Nat):Rat) ≤ 2*z^(2*n+1) := by
    apply Rat.not_lt.mp
    intro h
    have h4 := (Rat.lt_div_iff (Rat.natCast_pos.mpr (by omega : 0 < 2*n+1))).mp h
    rw [Rat.natCast_add, Rat.natCast_ofNat] at h4
    grind
  rw [series, show 2*(n+1)+1 = (2*n+1)+1+1 by omega, Rat.pow_succ _ (2*n+1+1),
      Rat.pow_succ _ (2*n+1)]
  grind

theorem finite_bounds (i : Nat) (hi : i ≤ T) :
    let z := (i:Rat)/((2*T+i:Nat):Rat)
    (tb i:Rat) ≤ U * series z 20 ∧
    U * (series z 20 + 3*z^41) ≤ (tb i:Rat)+16 := by
  let y := 2*T+i
  have hy : 0 < y := by unfold y T; omega
  have yp := Rat.natCast_pos.mpr hy
  have hm : 0 < (M:Rat) := by decide +kernel
  have hpos := Rat.mul_pos hm (Rat.pow_pos (n := 41) yp)
  have h := exhaustive i hi
  unfold check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hl := Rat.natCast_le_natCast.mpr h.1
  have hu := Rat.natCast_le_natCast.mpr h.2
  have he := scaled_series i y 20 hy (by decide)
  have s : ((scaled i y 20 * y * y:Nat):Rat) =
      M * series ((i:Rat)/y) 20 * (y:Rat)^41 := by
    rw [Rat.natCast_mul, Rat.natCast_mul, he, Rat.pow_succ _ 40, Rat.mul_assoc _ ((y:Rat)^40)]
  have hx := pow_ratio i y yp 41
  change (tb i:Rat) ≤ U * series ((i:Rat)/y) 20 ∧
    U * (series ((i:Rat)/y) 20 + 3*((i:Rat)/y)^41) ≤ (tb i:Rat)+16
  change ((tb i * (M*y^41):Nat):Rat) ≤ ((U * (scaled i y 20*y*y):Nat):Rat) at hl
  change ((U*(scaled i y 20*y*y+3*M*i^41):Nat):Rat) ≤ (((tb i+16)*(M*y^41):Nat):Rat) at hu
  rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_mul, s] at hl
  rw [Rat.natCast_mul, Rat.natCast_add, s, Rat.natCast_mul, Rat.natCast_mul,
      Rat.natCast_ofNat, Rat.natCast_pow, ← hx, Rat.natCast_mul, Rat.natCast_add (tb i) 16,
      Rat.natCast_ofNat, Rat.natCast_mul, Rat.natCast_pow] at hu
  constructor <;> apply Rat.le_of_mul_le_mul_right _ hpos <;> grind

theorem series_upper (z : Rat) (hz : 0 ≤ z) (hu : 3*z ≤ 1) (n : Nat) :
    series z n ≤ series z 20 + 3*z^41 := by
  have ht : ∀ k, series z (20+k) + 3*z^(2*(20+k)+1) ≤ series z 20 + 3*z^41 := by
    intro k
    induction k with
    | zero => exact Rat.le_refl
    | succ k ih => exact Rat.le_trans (tail_step z hz hu _) ih
  have hs : ∀ n k, series z n ≤ series z (n+k) := by
    intro n k
    induction k with
    | zero => exact Rat.le_refl
    | succ k ih =>
      have a := Rat.pow_nonneg (n := 2*(n+k)+1) hz
      have b : 0 ≤ 2*z^(2*(n+k)+1)/((2*(n+k)+1:Nat):Rat) := by
        apply Rat.not_lt.mp
        intro u
        have := (Rat.div_lt_iff (Rat.natCast_pos.mpr (show 0 < 2*(n+k)+1 by omega))).mp u
        grind
      rw [← Nat.add_assoc, series]
      grind
  have H := hs n 20
  rw [Nat.add_comm n 20] at H
  have v := ht n
  have w := Rat.pow_nonneg (n := 2*(20+n)+1) hz
  change series z n ≤ series z 20 + 3*z^41
  grind

/-- The cut defined by partial sums of U·2 atanh(i/(2T+i)) has
lower endpoint at least tb[i] and upper endpoint at most tb[i]+16. -/
theorem log_table_bound (i : Nat) (hi : i ≤ T) :
    let z := (i:Rat)/((2*T+i:Nat):Rat)
    (tb i:Rat) ≤ U * series z 20 ∧
    ∀ n : Nat, U * series z n ≤ (tb i:Rat)+16 := by
  intro z
  have h := finite_bounds i hi
  refine ⟨h.1, ?_⟩
  have hy : 0 < ((2*T+i:Nat):Rat) := Rat.natCast_pos.mpr (by unfold T; omega)
  have hz : 0 ≤ z := by
    apply Rat.not_lt.mp
    intro u
    have := (Rat.div_lt_iff hy).mp u
    have := Rat.natCast_nonneg (a := i)
    grind
  have hu : 3*z ≤ 1 := by
    have t := Rat.div_mul_cancel (a := (i:Rat)) (show ((2*T+i:Nat):Rat) ≠ 0 by grind)
    have r := Rat.natCast_le_natCast.mpr (show 3*i ≤ 2*T+i by omega)
    rw [Rat.natCast_mul, Rat.natCast_ofNat] at r
    apply Rat.le_of_mul_le_mul_right _ hy
    unfold z
    grind
  intro n
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (series_upper z hz hu n)
    Rat.natCast_nonneg) h.2

end L3.Table

namespace L3.Energy
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem cancellation (r star f P D : R)
    (hp : 2*P = r+star) (hd : 2*f*D = star-r) :
    (2/3)*P - (2/3)*f*D = (2/3)*r := by grind

theorem negative_sheet (r star P : R) (hp : 2*P = r+star) :
    -(4/3)*P = -(2/3)*(r+star) := by grind

/-- Abstract data for a symmetric energy on signed measures. -/
structure Form (M R : Type) [Sub M] [Field R] [LE R] where
  mass : M → R
  pair : M → M → R
  sub_mass : ∀ a b, mass (a-b) = mass a - mass b
  polar : ∀ a b, pair (a-b) (a-b) = pair a a - 2*pair a b + pair b b
  negative : ∀ a, mass a = 0 → pair a a ≤ 0

variable {M : Type} [Sub M]

theorem dual (I : Form M R) (a b : M) (h : I.mass a = I.mass b) :
    I.pair a a / 2 ≤ I.pair a b - I.pair b b / 2 := by
  have t := I.negative (a-b) (by rw [I.sub_mass, h]; grind)
  rw [I.polar] at t
  grind

theorem three_measures (I : Form M R) (x s d X S V : M)
    (hx : I.mass x = I.mass X) (hs : I.mass s = I.mass S)
    (hd : I.mass d = 0) (hv : I.mass V = I.mass S) :
    (I.pair x x + I.pair s s + I.pair d d)/2 ≤
      I.pair x X + I.pair s S + I.pair d (V-S) -
      (I.pair X X + I.pair S S + I.pair (V-S) (V-S))/2 := by
  have u := dual I x X hx
  have v := dual I s S hs
  have w := dual I d (V-S) (by rw [I.sub_mass, hv, hd]; grind)
  grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem coefficient_budget (n m E a b c err : R) :
    -(n*n)*E+n*(n-m)*(a+b)+n*m*c+err =
      -(n*n)*(E-a-b)+n*m*(c-a-b)+err := by grind

/-- Test the signed term against V₀−S₀. The paired contributions have
equal mass and cancel from the difference. -/
theorem mixed (I : Form M R) [Add M] (x s d X₀ S₀ V₀ P T : M)
    (addMass : ∀ a b, I.mass (a+b) = I.mass a + I.mass b)
    (subAdd : V₀+T-(S₀+T) = V₀-S₀)
    (hx : I.mass x = 1) (hs : I.mass s = 1) (hd : I.mass d = 0)
    (hx₀ : I.mass X₀ = 89940000/100000000)
    (hs₀ : I.mass S₀ = 89940000/100000000)
    (hv₀ : I.mass V₀ = 89940000/100000000)
    (hp : I.mass P = 10060000/100000000)
    (ht : I.mass T = 10060000/100000000) :
    (I.pair x x + I.pair s s + I.pair d d)/2 ≤
      I.pair x (X₀+P) + I.pair s (S₀+T) + I.pair d (V₀-S₀) -
      (I.pair (X₀+P) (X₀+P) + I.pair (S₀+T) (S₀+T) +
        I.pair (V₀-S₀) (V₀-S₀))/2 := by
  have h := three_measures I x s d (X₀+P) (S₀+T) (V₀+T)
    (by rw [addMass]; grind) (by rw [addMass]; grind) hd (by rw [addMass, addMass]; grind)
  rw [subAdd] at h
  exact h

def A : Rat := -119903000/100000000
def B : Rat := -268602000/100000000
def C : Rat := 91900000/100000000
def Elow : Rat := (-115262183)/100000000

theorem thresholds :
    72*72*(Elow-A-B) = decay ∧ 72*(C-A-B) = radius := by decide +kernel

theorem certified_rates (E : Rat) (he : Elow ≤ E) :
    decay ≤ 72*72*(E-A-B) ∧ 72*(C-A-B) ≤ radius := by
  rw [← thresholds.1, thresholds.2]
  grind
end L3.Energy

namespace L3
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- A rational embedding into the ambient ordered field. -/
structure Embedding (R : Type) [Field R] [LT R] where
  cast : Rat → R
  strict : ∀ {a b}, a < b → cast a < cast b
  numeral : ∀ n : Nat, cast (OfNat.ofNat n) = OfNat.ofNat n
  add : ∀ a b, cast (a+b) = cast a + cast b
  div : ∀ a b : Rat, b ≠ 0 → cast (a/b) = cast a / cast b

/-- Least upper bound of rational series approximants. -/
def SupCut (e : Embedding R) (s : Nat → Rat) (x : R) : Prop :=
  (∀ n, e.cast (s n) ≤ x) ∧ (∀ y : R, (∀ n, e.cast (s n) ≤ y) → x ≤ y)

omit [OrderedRing R] in
theorem cast_le (e : Embedding R) (a b : Rat) (h : a ≤ b) : e.cast a ≤ e.cast b := by
  by_cases he : a = b
  · rw [he]; exact Std.le_refl _
  exact Std.le_of_lt (e.strict (Rat.lt_of_le_of_ne h he))

omit [OrderedRing R] in
theorem log3_lt (e : Embedding R) (x : R) (hx : SupCut e log3Sum x) :
    x < 1098612289/1000000000 := by
  obtain ⟨q,hq,h⟩ := log3_bound
  have u := hx.2 (e.cast q) (fun n => cast_le e _ _ (h n))
  have v := e.strict hq
  rw [e.div _ _ (by decide +kernel)] at v
  rw [e.numeral, e.numeral] at v
  exact Std.lt_of_le_of_lt u v

open Table in
theorem log_table_error (e : Embedding R) (i : Nat) (hi : i ≤ T) (x : R)
    (hx : SupCut e (fun n => (U:Rat)*series ((i:Rat)/((2*T+i:Nat):Rat)) n) x) :
    0 ≤ x - e.cast (tb i) ∧ x - e.cast (tb i) ≤ 16 := by
  have h := log_table_bound i hi
  have l := Std.le_trans (cast_le e _ _ h.1) (hx.1 20)
  have u := hx.2 (e.cast ((tb i:Rat)+16)) (fun n => cast_le e _ _ (h.2 n))
  rw [e.add, e.numeral] at u
  grind
end L3

namespace L3.Table
open Std Lean.Grind Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast

def index (v e : Nat) := T*v/2^e - T
def lg (e i : Nat) := (e*tb T + tb i)/10000000

/-- Binary normalization places v/2^e in the grid cell of index i. -/
theorem normalize (v e : Nat) (lo : 2^e ≤ v) (hi : v < 2^(e+1)) :
    let i := index v e
    i < T ∧ (T+i)*2^e ≤ T*v ∧ T*v < (T+i+1)*2^e := by
  have hp : 0 < 2^e := Nat.pow_pos (by decide)
  have l : T ≤ T*v/2^e := (Nat.le_div_iff_mul_le hp).mpr (Nat.mul_le_mul_left _ lo)
  have u : T*v/2^e < 2*T := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.pow_succ] at hi
    have := Nat.mul_lt_mul_of_pos_left hi (show 0 < T by decide)
    rw [show 2*T*2^e = T*(2^e*2) by grind]
    exact this
  dsimp only [index]
  rw [Nat.add_sub_of_le l]
  exact ⟨by omega, Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hp).mp (by omega)⟩

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def TableCut (emb : Embedding R) (i : Nat) (x : R) :=
  SupCut emb (fun n => (U:Rat)*series ((i:Rat)/((2*T+i:Nat):Rat)) n) x

/-- Combine table errors, mantissa loss and final integer truncation.
The analytic input is a one-cell bound on log, in units of 10⁻¹⁵.
The output is in units of 10⁻⁸. -/
theorem lg_error (emb : Embedding R) (e i : Nat) (he : e ≤ 126) (hi : i ≤ T)
    (x₂ xᵢ r : R) (h₂ : TableCut emb T x₂) (hᵢ : TableCut emb i xᵢ)
    (cell : 0 ≤ 10000000*r - (e*x₂+xᵢ) ∧
      10000000*r - (e*x₂+xᵢ) ≤ 1000000000000000/262144) :
    0 ≤ r - (lg e i:R) ∧ r - (lg e i:R) < 400 := by
  have a := log_table_error emb T (by omega) x₂ h₂
  have b := log_table_error emb i hi xᵢ hᵢ
  have ce : ∀ k : Nat, emb.cast k = (k:R) := by
    intro k
    induction k with
    | zero => rw [Rat.natCast_ofNat, Semiring.natCast_zero, emb.numeral]
    | succ k ih => rw [Rat.natCast_add, Rat.natCast_ofNat, Semiring.natCast_succ, emb.add, ih, emb.numeral]
  rw [ce] at a b
  have en := natCast_nonneg (R := R) (a := e)
  have l := mul_le_mul_of_nonneg_left a.1 en
  have u := mul_le_mul_of_nonneg_left a.2 en
  have ee := natCast_le_natCast_of_le (R := R) _ _ he
  have sl := natCast_le_natCast_of_le (R := R) _ _
    (show 10000000*lg e i ≤ e*tb T+tb i by unfold lg; omega)
  have su := natCast_le_natCast_of_le (R := R) _ _
    (show e*tb T+tb i ≤ 10000000*lg e i + 9999999 by unfold lg; omega)
  simp only [Semiring.natCast_add, Semiring.natCast_mul] at ee sl su
  grind

theorem log_difference (x y a b : R) (hx : 0 ≤ x-a ∧ x-a < 400)
    (hy : 0 ≤ y-b ∧ y-b < 400) :
    a-b-400 < x-y ∧ x-y < a-b+400 := by grind

end L3.Table
