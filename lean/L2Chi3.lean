import EnergyCertificate
import MeasureTheorem

namespace L3
open Std Lean.Grind Lean.Grind.OrderedRing Measure
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

/-- Congruence for the scaled determinant after removing denominators
prime to p. The last implication transports zeros of the cleared pencil. -/
structure GoodReduction (p : Nat) (P : Pencil) where
  fieldLaws : PrimeLaws p
  R : Pencil
  c : Int
  ε : Int
  F : Int → Int
  G : Int → Int
  H : Int → Int
  unit : ¬ (p:Int) ∣ c
  top : ¬ (p:Int) ∣ R.lc
  f : ∀ x, ¬ (p:Int) ∣ F x
  g : ∀ x, ¬ (p:Int) ∣ G x
  h : ∀ x, ¬ (p:Int) ∣ H x
  reduction : ∀ y, (p:Int) ∣ hom R.lc y 1 R.low -
    c*F (ε*y)*G (ε*y)^((p-1)/2)*H (ε*y)^((p-1)/2)
  transfer : ∀ x, P.eval x = 0 → R.eval ((p:Rat)^2*x) = 0

theorem reduction_nonzero {p : Nat} {P : Pencil} (g : GoodReduction p P) (x : Rat) :
    P.eval x ≠ 0 :=
  fun h => product_chart g.fieldLaws g.R g.c g.ε g.F g.G g.H g.unit g.top g.f g.g g.h
    g.reduction x (g.transfer x h)

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def dirichlet (R : Type) [Field R] : Nat → R
  | 0 => 0
  | n+1 => dirichlet R n + (1/(3*(n:R)+1)^2 - 1/(3*(n:R)+2)^2)

def IsL3 (X : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n ≥ N, -ε < dirichlet R n-X ∧ dirichlet R n-X < ε

def D (R : Type) [Field R] : R := 219887046848/100000000
def Λ (R : Type) [Field R] : R := 5953/4+289*(1098613/1000000)
def ρ (R : Type) [Field R] : R := 154224/1000

/-- Outstanding inputs, indexed by good scales. The measure theorem uses
only the eventual bounds. No assertions about existence are postulated. -/
structure Bridges (A : Analysis R) (X : R) where
  embedding : Embedding R
  logThree : R
  series3 : SupCut embedding log3Sum logThree
  scales : Scales R
  cleared : Nat → Pencil
  multiplier : Nat → Nat
  raw : Nat → List R
  degree : ∀ k, ((cleared k).low.length:R) ≤ 26*(scales.p k:R)
  good : ∀ k, GoodReduction (scales.p k) (cleared k)
  identity : ∀ k w, realEval (cleared k).lc (2*X+w) (cleared k).low =
    horner w ((raw k).map fun x => (multiplier k:R)*x)
  denominator : ∀ ε : R, 0 < ε → ∃ K : Nat, ∀ k ≥ K,
    (multiplier k:R) ≤ A.E ((5953/4+289*logThree + ε)*(scales.p k:R)*(scales.p k:R))
  energy : ∀ ε : R, 0 < ε → ∃ K : Nat, ∀ k ≥ K,
    Taylor (A.E ((ε-D R)*(scales.p k:R)*(scales.p k:R)))
      (A.E (ρ R*(scales.p k:R))) (raw k)

def assemble (A : Analysis R) (X : R) (B : Bridges A X) :
    Family A X 26 (D R-(5953/4+289*B.logThree)) (ρ R) where
  S := B.scales
  P := B.cleared
  cs := fun k => (B.raw k).map fun x => (B.multiplier k:R)*x
  degree := B.degree
  nonzero := fun k => reduction_nonzero (B.good k)
  expansion := B.identity
  small := by
    intro δ hδ
    have hp : 0 < δ/2 := by grind
    obtain ⟨J,hJ⟩ := B.denominator _ hp
    obtain ⟨K,hK⟩ := B.energy _ hp
    refine ⟨J+K, ?_⟩
    intro k hk
    exact merge_bounds A _ _ _ _ _ _ natCast_nonneg (hJ k (by omega))
      _ (hK k (by omega))

theorem real_constants (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R] :
    0 < D R-Λ R ∧ 0 < ρ R ∧ 26*ρ R/(D R-Λ R) < 1019997/100000 := by
  unfold D Λ ρ
  have hp : (0:R) < 219887046848/100000000-(5953/4+289*(1098613/1000000)) := by grind
  refine ⟨hp, by grind, ?_⟩
  apply Std.not_le.mp
  intro h
  have h' := mul_le_mul_of_nonneg_right h (Std.le_of_lt hp)
  rw [Field.div_mul_cancel (by grind)] at h'
  grind

theorem exact_ratio (A : Analysis R) (X : R) (B : Bridges A X) :
    let m := 26*ρ R / (D R-(5953/4+289*B.logThree))
    m < 1019997/100000 ∧ MeasureLE A X m := by
  have h := log3_lt B.embedding B.logThree B.series3
  have h₁ := (real_constants R).1
  unfold Λ at h₁
  have hp : 0 < D R-(5953/4+289*B.logThree) := by grind
  refine ⟨?_, measure A X 26 _ _ (by grind) hp (real_constants R).2.1 (assemble A X B)⟩
  apply Std.not_le.mp
  intro he
  have ht := mul_le_mul_of_nonneg_right he (Std.le_of_lt hp)
  rw [Field.div_mul_cancel (by grind)] at ht
  unfold D ρ at ht
  grind

/-- Conditional on the explicitly stated W3 bridge work, a strict bound in
the eventual rational-approximation sense, including non-reduced fractions. -/
theorem conditional_record (A : Analysis R)
    (construction : ∀ X : R, IsL3 X → Bridges A X) (X : R) (hX : IsL3 X) :
    ∃ m : R, m < 1019997/100000 ∧ MeasureLE A X m := by
  exact ⟨_, exact_ratio A X (construction X hX)⟩
end L3
