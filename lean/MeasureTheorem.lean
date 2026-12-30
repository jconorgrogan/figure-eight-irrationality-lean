import ChebotarevWitness257
import ArithmeticBound

namespace L3.Measure
open Std Lean.Grind Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Real exponential laws and eventual growth of log on positive integers. -/
structure Analysis (R : Type) [Field R] [LE R] [LT R] where
  E : R → R
  L : Nat → R
  positive : ∀ t, 0 < E t
  add : ∀ s t, E (s+t) = E s * E t
  mono : ∀ {s t}, s < t → E s < E t
  zero : E 0 = 1
  two : 2 ≤ E 1
  inverse : ∀ b : Nat, 0 < b → E (L b) = b
  grows : ∀ a C : R, 0 < a → ∃ B : Nat, ∀ b ≥ B, C < a*L b

/-- Two-sided bound, avoiding any convention for the logarithm at zero. -/
def Box (x A : R) := -A ≤ x ∧ x ≤ A

theorem box_mul {x y A B : R} (h : Box x A) (g : Box y B) : Box (x*y) (A*B) := by
  unfold Box at *
  have ha : 0 ≤ A := by grind
  have hb : 0 ≤ B := by grind
  by_cases hy : 0 ≤ y
  · have t := mul_le_mul_of_nonneg_right h.1 hy
    have u := mul_le_mul_of_nonneg_right h.2 hy
    have v := mul_le_mul_of_nonneg_left g.2 ha
    grind
  · have hn : 0 ≤ -y := by grind
    have t := mul_le_mul_of_nonneg_right h.1 hn
    have u := mul_le_mul_of_nonneg_right h.2 hn
    have v := mul_le_mul_of_nonneg_left g.1 ha
    grind

def horner (w : R) : List R → R
  | [] => 0
  | a::as => a + w * horner w as

/-- The m-th Taylor coefficient is bounded by B·H^m, including m=0. -/
def Taylor (B H : R) : List R → Prop
  | [] => True
  | a::as => Box a B ∧ Taylor (B*H) H as

theorem geometric (w B H : R) (hb : 0 < B) (hh : 0 < H)
    (hw : Box (w*H) (1/2)) (cs : List R) (h : Taylor B H cs) :
    Box (horner w cs) (2*B) := by
  induction cs generalizing B with
  | nil => unfold Box; rw [horner]; grind
  | cons a cs ih =>
    rw [Taylor] at h
    have hu := ih _ (mul_pos hb hh) h.2
    have hw' : Box w ((1/2)/H) := by
      have e := Field.div_mul_cancel (x := (1/2:R)) (y := H) (by grind)
      unfold Box at *
      constructor
      · apply Std.not_lt.mp
        intro f
        have := mul_lt_mul_of_pos_right f hh
        grind
      · apply Std.not_lt.mp
        intro f
        have := mul_lt_mul_of_pos_right f hh
        grind
    have t := box_mul hw' hu
    have e := Field.div_mul_cancel (x := (1/2:R)) (y := H) (by grind)
    rw [show ((1/2)/H)*(2*(B*H)) = (((1/2)/H)*H)*(2*B) by grind, e,
        show (1/2:R)*(2*B) = B by grind] at t
    have s := h.1
    rw [horner]
    unfold Box at *
    grind

def realEval (l : Int) (x : R) : List Int → R
  | [] => l
  | a::as => a + x * realEval l x as

theorem clear_den (l a : Int) (b : Nat) (hb : 0 < b) (cs : List Int) :
    ((hom l a b cs):R) = (b:R)^cs.length * realEval l ((a:R)/b) cs := by
  have hp := pos_natCast_of_pos (R := R) b hb
  have e := Field.div_mul_cancel (x := (a:R)) (y := (b:R)) (by grind)
  induction cs with
  | nil => rw [hom, realEval, List.length_nil, Semiring.pow_zero]; grind
  | cons c cs ih =>
    rw [hom, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul, Ring.intCast_pow,
      Ring.intCast_natCast, ih, List.length_cons, Semiring.pow_succ, realEval]
    grind

theorem integral_gap (z : Int) (hz : z ≠ 0) {C : R} (h : Box (z:R) C) : 1 ≤ C := by
  unfold Box at h
  by_cases u : 0 < z
  · have w := natCast_le_natCast_of_le (R := R) 1 z.toNat (by omega)
    rw [Semiring.natCast_one, ← Ring.intCast_natCast, show (z.toNat:Int) = z by omega] at w
    grind
  · have w := natCast_le_natCast_of_le (R := R) 1 (-z).toNat (by omega)
    rw [Semiring.natCast_one, ← Ring.intCast_natCast, show ((-z).toNat:Int) = -z by omega,
        Ring.intCast_neg] at w
    grind

theorem exp_pow (A : Analysis R) (b : Nat) (hb : 0 < b) (k : Nat) :
    A.E ((k:R)*A.L b) = (b:R)^k := by
  induction k with
  | zero => rw [Semiring.natCast_zero, Semiring.zero_mul, A.zero, Semiring.pow_zero]
  | succ k ih =>
    rw [Semiring.natCast_succ, show ((k:R)+1)*A.L b = (k:R)*A.L b+A.L b by grind, A.add, ih,
        A.inverse _ hb, Semiring.pow_succ]

/-- Unbounded scales whose successive ratios have eventual upper bound
v/u for every 0 < u < v. Primality is unnecessary in this deduction. -/
structure Scales (R : Type) [Field R] [LE R] [LT R] where
  p : Nat → Nat
  unbounded : ∀ k : Nat, ∀ x : R, ∃ j ≥ k, x < (p j:R)
  ratios : ∀ u v : R, 0 < u → u < v → ∃ K : Nat, ∀ k ≥ K,
    u * (p (k+1):R) ≤ v * (p k:R)

theorem crossing (f : Nat → R) (x : R) (K j : Nat) (hj : K ≤ j)
    (lo : f K ≤ x) (hi : x < f j) :
    ∃ k ≥ K, f k ≤ x ∧ x < f (k+1) := by
  induction j with
  | zero =>
    have : K = 0 := by omega
    subst K
    grind
  | succ j ih =>
    by_cases hj' : K ≤ j
    · by_cases h : f j ≤ x
      · exact ⟨j,hj',h,hi⟩
      exact ih hj' (Std.not_le.mp h)
    have : K = j+1 := by omega
    subst K
    grind

theorem window (S : Scales R) (u v : R) (hu : 0 < u) (hv : u < v) (K : Nat) :
    ∃ C : R, ∀ T : R, C < u*T → ∃ k ≥ K, u*T < (S.p k:R) ∧ (S.p k:R) ≤ v*T := by
  obtain ⟨J,hj⟩ := S.ratios u v hu hv
  refine ⟨(S.p (J+K):R), ?_⟩
  intro T ht
  obtain ⟨j,hj',high⟩ := S.unbounded (J+K) (u*T)
  obtain ⟨k,hk,low,high'⟩ := crossing (fun n => (S.p n:R)) (u*T)
    (J+K) j hj' (Std.le_of_lt ht) high
  refine ⟨k+1, by omega, high', ?_⟩
  have z := hj k (by omega)
  have t := mul_le_mul_of_nonneg_left low (show 0 ≤ v by grind)
  apply Std.not_lt.mp
  intro f
  have := mul_lt_mul_of_pos_left f hu
  grind

theorem choose_slack (d η ρ μ : R) (hd : 0 < d) (he : 0 < η) (hr : 0 < ρ)
    (ht : d*ρ/η < μ) :
    ∃ u v δ : R, 0 < u ∧ u < v ∧ ρ*v < μ ∧ 0 < δ ∧ d < (η-2*δ)*u := by
  let s := d/η
  let t := μ/ρ
  have es : s*η = d := Field.div_mul_cancel (by grind)
  have et : t*ρ = μ := Field.div_mul_cancel (by grind)
  have h1 := mul_lt_mul_of_pos_right ht he
  rw [Field.div_mul_cancel (by grind)] at h1
  have hs : 0 < s := by
    apply Std.not_le.mp
    intro h
    have := mul_le_mul_of_nonneg_right h (Std.le_of_lt he)
    grind
  have hst : s < t := by
    apply Std.not_le.mp
    intro h
    have := mul_le_mul_of_nonneg_right h (Std.le_of_lt (mul_pos he hr))
    have := congrArg (fun x => x*ρ) es
    have := congrArg (fun x => x*η) et
    grind
  let u := (s+t)/2
  let v := (u+t)/2
  have hsu : s < u := by unfold u; grind
  have huv : u < v := by unfold v u; grind
  have hvt : v < t := by unfold v u; grind
  have hvr := mul_lt_mul_of_pos_right hvt hr
  have hu : 0 < u := by grind
  have hd' := mul_lt_mul_of_pos_right hsu he
  let δ := (η*u-d)/(4*u)
  have eδ : δ*(4*u) = η*u-d := Field.div_mul_cancel (by grind)
  have hδ : 0 < δ := by
    apply Std.not_le.mp
    intro h
    have := mul_le_mul_of_nonneg_right h (Std.le_of_lt hu)
    grind
  exact ⟨u,v,δ,hu,huv,by grind,hδ,by grind⟩

/-- The factor of two in 2ξ costs a constant in the logarithm. -/
theorem near (A : Analysis R) (t r w : R) (h : r+2 < t)
    (hw : Box w (A.E (-t))) : Box ((-2*w)*A.E r) (1/2) := by
  have he := A.mono (show 1+1+(-t+r) < 0 by grind)
  rw [A.zero, A.add, A.add 1, A.add] at he
  have h4 := mul_le_mul_of_nonneg_right A.two (Std.le_of_lt (A.positive 1))
  have h2 := A.two
  have z := mul_le_mul_of_nonneg_right (show 4 ≤ A.E 1*A.E 1 by grind)
    (Std.le_of_lt (mul_pos (A.positive (-t)) (A.positive r)))
  have l := mul_le_mul_of_nonneg_right hw.1 (Std.le_of_lt (A.positive r))
  have u := mul_le_mul_of_nonneg_right hw.2 (Std.le_of_lt (A.positive r))
  unfold Box
  grind

theorem exponent_gap (d η δ u N T k : R) (hd : 0 < d) (hu : 0 < u)
    (ht : 0 < T) (hs : d < (η-2*δ)*u) (hn : u*T < N)
    (hn1 : 1 < N) (hg : 1 < δ*N) (hk : k ≤ d*N) :
    k*T + 1 + (δ-η)*N*N < 0 := by
  have hp : 0 < η-2*δ := by
    apply Std.not_le.mp
    intro h
    have := mul_le_mul_of_nonneg_right h (Std.le_of_lt hu)
    grind
  have a := mul_lt_mul_of_pos_right hs ht
  have b := mul_lt_mul_of_pos_left hn hp
  have c := mul_lt_mul_of_pos_right (show d*T < (η-2*δ)*N by grind) (show 0 < N by grind)
  have e := mul_lt_mul_of_pos_right hg (show 0 < N by grind)
  have f := mul_le_mul_of_nonneg_right hk (Std.le_of_lt ht)
  grind

theorem impossible (A : Analysis R) (P : Pencil) (a : Int) (b : Nat) (hb : 0 < b)
    (D : R) (hn : P.eval ((a:Rat)/(b:Rat)) ≠ 0)
    (h : Box (realEval P.lc ((a:R)/(b:R)) P.low) (2*A.E D))
    (hg : (P.low.length:R)*A.L b + 1 + D < 0) : False := by
  have hz : hom P.lc a b P.low ≠ 0 := by
    intro z
    have t := homogenize P.lc a b (by omega) P.low
    rw [z, Rat.intCast_zero, Rat.intCast_natCast] at t
    have t' := Rat.mul_eq_zero.mp t.symm
    exact t'.elim (fun h0 => Rat.ne_of_gt (Rat.pow_pos (Rat.natCast_pos.mpr hb)) h0) hn
  have he := A.mono hg
  rw [A.zero, A.add, A.add, exp_pow A _ hb] at he
  have p : 0 < (b:R)^P.low.length := by rw [← exp_pow A _ hb]; exact A.positive _
  have hh := box_mul (show Box ((b:R)^P.low.length) ((b:R)^P.low.length) by
    unfold Box; grind) h
  rw [← clear_den P.lc a b hb] at hh
  have lo := integral_gap _ hz hh
  have u := mul_le_mul_of_nonneg_right A.two (Std.le_of_lt (mul_pos p (A.positive D)))
  grind

/-- Equivalent upper-bound formulation of μ(X) ≤ m, using all exponents above m. -/
def MeasureLE (A : Analysis R) (X m : R) : Prop :=
  ∀ μ : R, m < μ → ∃ B : Nat, ∀ b ≥ B, ∀ a : Int,
    ¬ Box (X - (a:R)/b) (A.E (-(μ*A.L b)))

/-- P is the integer-cleared polynomial, cs its Taylor expansion at 2X.
The eventual quantifier for every δ encodes the uniform o(N²). -/
structure Family (A : Analysis R) (X d η ρ : R) where
  S : Scales R
  P : Nat → Pencil
  cs : Nat → List R
  degree : ∀ k, ((P k).low.length:R) ≤ d*(S.p k:R)
  nonzero : ∀ k q, (P k).eval q ≠ 0
  expansion : ∀ k w, realEval (P k).lc (2*X+w) (P k).low = horner w (cs k)
  small : ∀ δ : R, 0 < δ → ∃ K : Nat, ∀ k ≥ K,
    Taylor (A.E ((δ-η)*(S.p k:R)*(S.p k:R))) (A.E (ρ*(S.p k:R))) (cs k)

theorem measure (A : Analysis R) (X d η ρ : R) (hd : 0 < d) (he : 0 < η)
    (hr : 0 < ρ) (F : Family A X d η ρ) : MeasureLE A X (d*ρ/η) := by
  intro μ hμ
  obtain ⟨u,v,δ,hu,hv,hρ,hδ,hs⟩ := choose_slack d η ρ μ hd he hr hμ
  obtain ⟨K,hK⟩ := F.small δ hδ
  obtain ⟨C,hC⟩ := window F.S u v hu hv K
  obtain ⟨b₀,h₀⟩ := A.grows u C hu
  obtain ⟨b₁,h₁⟩ := A.grows u 1 hu
  obtain ⟨b₂,h₂⟩ := A.grows (δ*u) 1 (mul_pos hδ hu)
  obtain ⟨b₃,h₃⟩ := A.grows (μ-ρ*v) 2 (by grind)
  obtain ⟨b₄,h₄⟩ := A.grows 1 0 (by grind)
  refine ⟨1+b₀+b₁+b₂+b₃+b₄, ?_⟩
  intro b hb a ha
  have hb' : 0 < b := by omega
  obtain ⟨k,hk,hn,hn'⟩ := hC (A.L b) (h₀ b (by omega))
  have h1 := h₁ b (by omega)
  have h2 := h₂ b (by omega)
  have h3 := h₃ b (by omega)
  have h4 := h₄ b (by omega)
  have hp := mul_lt_mul_of_pos_left hn hδ
  have hq := mul_le_mul_of_nonneg_left hn' (Std.le_of_lt hr)
  have hw := near A _ (ρ*(F.S.p k:R)) _ (by grind : ρ*(F.S.p k:R)+2 < μ*A.L b) ha
  have ht := geometric _ _ _ (A.positive _) (A.positive _) hw _ (hK k hk)
  rw [← F.expansion] at ht
  have id : 2*X + -2*(X-(a:R)/b) = ((2*a:Int):R)/(b:R) := by
    rw [Ring.intCast_mul, Ring.intCast_ofNat, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    grind
  rw [id] at ht
  apply impossible A (F.P k) (2*a) b hb' _ (F.nonzero k _) ht
  exact exponent_gap d η δ u _ _ _ hd hu (by grind) hs hn (by grind) (by grind) (F.degree k)

/-- Multiplication by the clearing factor changes only the base bound. -/
theorem clear_taylor (q B H : R) (hq : 0 ≤ q) (hh : 0 < H)
    (cs : List R) (h : Taylor B H cs) (C : R) (hc : q*B ≤ C) :
    Taylor C H (cs.map fun x => q*x) := by
  induction cs generalizing B C with
  | nil => exact True.intro
  | cons a cs ih =>
    rw [Taylor] at h
    rw [List.map_cons, Taylor]
    have l := mul_le_mul_of_nonneg_left h.1.1 hq
    have u := mul_le_mul_of_nonneg_left h.1.2 hq
    have t := mul_le_mul_of_nonneg_right hc (Std.le_of_lt hh)
    exact ⟨by unfold Box; grind, ih _ h.2 _ (by grind)⟩

theorem merge_bounds (A : Analysis R) (D Λ δ N ρ q : R) (hq : 0 ≤ q)
    (hu : q ≤ A.E ((Λ+δ/2)*N*N)) (cs : List R)
    (h : Taylor (A.E ((δ/2-D)*N*N)) (A.E (ρ*N)) cs) :
    Taylor (A.E ((δ-(D-Λ))*N*N)) (A.E (ρ*N)) (cs.map fun x => q*x) := by
  apply clear_taylor q _ _ hq (A.positive _) cs h
  rw [show (δ-(D-Λ))*N*N = (Λ+δ/2)*N*N+(δ/2-D)*N*N by grind, A.add]
  exact mul_le_mul_of_nonneg_right hu (Std.le_of_lt (A.positive _))

end L3.Measure
