import WitnessTransfer
import EnergyCertificate
import MeasureTheorem

namespace L3
open Std Lean.Grind Lean.Grind.OrderedRing Measure
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

/-- Congruence for the scaled determinant after removing denominators
prime to p. The last identity relates the two normalizations. -/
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
  factor : Rat
  transfer : ∀ x, R.eval ((p:Rat)^2*x) = factor * P.eval x

theorem reduction_nonzero {p : Nat} {P : Pencil} (g : GoodReduction p P) (x : Rat) :
    P.eval x ≠ 0 :=
  fun h => product_chart g.fieldLaws g.R g.c g.ε g.F g.G g.H g.unit g.top g.f g.g g.h
    g.reduction x (by rw [g.transfer, h, Rat.mul_zero])

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def dirichlet (R : Type) [Field R] : Nat → R
  | 0 => 0
  | n+1 => dirichlet R n + (1/(3*(n:R)+1)^2 - 1/(3*(n:R)+2)^2)

def IsL3 (X : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n ≥ N, -ε < dirichlet R n-X ∧ dirichlet R n-X < ε

def D (R : Type) [Field R] : R := 1416490763328/100000000
def Λ (R : Type) [Field R] : R := 9635719281/1000000+1849*(1098612289/1000000000)
def ρ (R : Type) [Field R] : R := 34589160/100000

/-- Outstanding inputs, indexed by good scales. The measure theorem uses
only the eventual bounds. No assertions about existence are postulated. -/
structure Bridges (A : Analysis R) (X : R) where
  embedding : Embedding R
  series3 : SupCut embedding log3Sum (A.L 3)
  scales : Scales R
  cleared : Nat → Pencil
  multiplier : Nat → Nat
  raw : Nat → List R
  degree : ∀ k, ((cleared k).low.length:R) ≤ 67*(scales.p k:R)
  good : ∀ k, GoodReduction (scales.p k) (cleared k)
  identity : ∀ k w, realEval (cleared k).lc (2*X+w) (cleared k).low =
    horner w ((raw k).map fun x => (multiplier k:R)*x)
  denominator : ∀ ε : R, 0 < ε → ∃ K : Nat, ∀ k ≥ K,
    (multiplier k:R) ≤ A.E ((embedding.cast finiteLoss+1849*A.L 3 + ε)*(scales.p k:R)*(scales.p k:R))
  energy : ∀ ε : R, 0 < ε → ∃ K : Nat, ∀ k ≥ K,
    Taylor (A.E ((ε-embedding.cast (72*72*(Energy.Elow-Energy.A-Energy.B)))*(scales.p k:R)*(scales.p k:R)))
      (A.E (embedding.cast (72*(Energy.C-Energy.A-Energy.B))*(scales.p k:R))) (raw k)

theorem rates (e : Embedding R) :
    e.cast (72*72*(Energy.Elow-Energy.A-Energy.B)) = D R ∧
    e.cast (72*(Energy.C-Energy.A-Energy.B)) = ρ R := by
  rw [Energy.thresholds.1, Energy.thresholds.2]
  unfold decay radius D ρ
  rw [e.div _ _ (by decide +kernel), e.div _ _ (by decide +kernel),
      e.numeral, e.numeral, e.numeral, e.numeral]
  exact ⟨rfl,rfl⟩

theorem round_budget (e : Embedding R) :
    e.cast finiteLoss < 9635719281/1000000 := by
  have h := e.strict integral_certificate.2.2.2.2
  unfold budget at h
  rw [e.div _ _ (by decide +kernel), e.numeral, e.numeral] at h
  exact h

def assemble (A : Analysis R) (X : R) (B : Bridges A X) :
    Family A X 67 (D R-(9635719281/1000000+1849*A.L 3)) (ρ R) where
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
    have h := hK k (by omega)
    rw [(rates B.embedding).1, (rates B.embedding).2] at h
    have hq : (B.multiplier k:R) ≤ A.E
        ((9635719281/1000000+1849*A.L 3 + δ/2)*(B.scales.p k:R)*(B.scales.p k:R)) := by
      apply Std.le_trans (hJ k (by omega))
      have t := round_budget B.embedding
      have hn : (0:R) ≤ B.scales.p k := natCast_nonneg
      have u := mul_le_mul_of_nonneg_right
        (show B.embedding.cast finiteLoss + 1849*A.L 3 + δ/2 ≤
          9635719281/1000000 + 1849*A.L 3 + δ/2 by grind) hn
      have mono : ∀ {s t}, s ≤ t → A.E s ≤ A.E t := by
        intro s t hst
        by_cases eq : s = t
        · rw [eq]; exact Std.le_refl _
        exact Std.le_of_lt (A.mono (by grind))
      exact mono (mul_le_mul_of_nonneg_right u hn)
    exact merge_bounds A _ _ _ _ _ _ natCast_nonneg hq _ h

theorem real_constants (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R] :
    0 < D R-Λ R ∧ 0 < ρ R ∧ 67*ρ R/(D R-Λ R) < 9277859/1000000 := by
  unfold D Λ ρ
  have hp : (0:R) < 1416490763328/100000000-(9635719281/1000000+1849*(1098612289/1000000000)) := by grind
  refine ⟨hp, by grind, ?_⟩
  apply Std.not_le.mp
  intro h
  have h' := mul_le_mul_of_nonneg_right h (Std.le_of_lt hp)
  rw [Field.div_mul_cancel (by grind)] at h'
  grind

theorem exact_ratio (A : Analysis R) (X : R) (B : Bridges A X) :
    let m := 67*ρ R / (D R-(9635719281/1000000+1849*A.L 3))
    m < 9277859/1000000 ∧ MeasureLE A X m := by
  have h := log3_lt B.embedding (A.L 3) B.series3
  have h₁ := (real_constants R).1
  unfold Λ at h₁
  have hp : 0 < D R-(9635719281/1000000+1849*A.L 3) := by grind
  refine ⟨?_, measure A X 67 _ _ (by grind) hp (real_constants R).2.1 (assemble A X B)⟩
  apply Std.not_le.mp
  intro he
  have ht := mul_le_mul_of_nonneg_right he (Std.le_of_lt hp)
  rw [Field.div_mul_cancel (by grind)] at ht
  unfold D ρ at ht
  grind

/-- Strict slack for the paired Dirichlet series. -/
theorem conditional_strict (A : Analysis R)
    (construction : ∀ X : R, IsL3 X → Bridges A X) (X : R) (hX : IsL3 X) :
    ∃ m : R, m < 9277859/1000000 ∧ MeasureLE A X m :=
  ⟨_, exact_ratio A X (construction X hX)⟩

theorem conditional_single_digit_record (A : Analysis R)
    (construction : ∀ X : R, IsL3 X → Bridges A X) (X : R) (hX : IsL3 X) :
    MeasureLE A X (9277859/1000000) := by
  obtain ⟨m, hm, h⟩ := conditional_strict A construction X hX
  exact fun μ hμ => h μ (Std.lt_trans hm hμ)

end L3
