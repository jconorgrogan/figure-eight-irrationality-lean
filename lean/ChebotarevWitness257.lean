import Coefficients257

namespace L3.F257
set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

abbrev Poly := List Nat
def add : Poly → Poly → Poly
  | [], b => b
  | a, [] => a
  | x::xs, y::ys => ((x+y)%257) :: add xs ys

def mul (a b : Poly) : Poly :=
  a.foldr (fun x r => add (b.map fun y => (x*y)%257) (0::r)) []

def deriv (a : Poly) : Poly :=
  a.tail.zipIdx 1 |>.map fun (x,i) => x*i%257

def frob : Poly := [0,256] ++ List.replicate 255 0 ++ [1]
def eval (a : Poly) (x : Nat) : Nat :=
  a.foldr (fun c r => (c+x*r)%257) 0

def exactDegree (a : Poly) (n lc : Nat) : Prop :=
  a.length = n+1 ∧ a.getLast? = some lc ∧ 0 < lc ∧ lc < 257 ∧ a.all (· < 257)

theorem degrees : exactDegree F0 67 58 ∧ exactDegree F1 67 195 ∧ exactDegree Fm 67 126 := by
  unfold exactDegree
  decide +kernel

theorem constants : F0.head? = some 181 ∧ F1.head? = some 174 ∧ Fm.head? = some 81 :=
  by decide +kernel

theorem product : mul (mul F0 F1) Fm = G := by decide +kernel
theorem derivative : deriv G = derG := by decide +kernel

-- Explicit polynomials for 1, padded to the exact length of each unreduced sum.
theorem bezoutDerivative :
    add (mul A G) (mul B (deriv G)) = 1 :: List.replicate 400 0 := by
  rw [derivative]
  decide +kernel

theorem bezoutFrobenius :
    add (mul C G) (mul D frob) = 1 :: List.replicate 457 0 := by
  decide +kernel

theorem divisionFrobenius : add (mul Q G) R = frob ∧ R.length ≤ 201 := by
  decide +kernel

theorem bezoutRemainder : add (mul E G) (mul D R) = 1 :: List.replicate 400 0 := by
  decide +kernel

theorem noRoots : ∀ x : Fin 257, eval G x.val ≠ 0 := by decide +kernel
end L3.F257

namespace L3
/-- Integer pencil after removing any common denominator prime to p.
The list stores the lower coefficients in increasing order. -/
structure Pencil where
  lc : Int
  low : List Int

def hom (l a b : Int) : List Int → Int
  | [] => l
  | c::cs => c*b^(cs.length+1) + a*hom l a b cs

def value (l : Int) (x : Rat) : List Int → Rat
  | [] => l
  | c::cs => c+x*value l x cs

def Pencil.eval (P : Pencil) (x : Rat) := value P.lc x P.low

theorem homogenize (l a b : Int) (hb : b ≠ 0) (cs : List Int) :
    (hom l a b cs : Rat) = (b:Rat)^cs.length * value l ((a:Rat)/b) cs := by
  have h := Rat.div_mul_cancel (a := (a:Rat)) (show (b:Rat) ≠ 0 by simpa using hb)
  induction cs with
  | nil => simp [hom, value]
  | cons c cs ih =>
    simp only [hom, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_pow, ih,
      value, List.length_cons, Rat.pow_succ]
    grind

/-- Only the elementary field properties of residues are needed. -/
structure PrimeLaws (p : Nat) : Prop where
  gt : 1 < p
  mul : ∀ a b : Int, ¬ (p:Int) ∣ a → ¬ (p:Int) ∣ b → ¬ (p:Int) ∣ a*b
  ratio : ∀ a b : Int, ¬ (p:Int) ∣ b → ∃ x : Int, (p:Int) ∣ a-b*x

theorem pow_unit {p : Nat} (hp : PrimeLaws p) (x : Int) (hx : ¬ (p:Int) ∣ x)
    (n : Nat) : ¬ (p:Int) ∣ x^n := by
  induction n with
  | zero =>
    rw [Int.pow_zero]
    intro h
    have t := Int.natCast_dvd_natCast.mp (show (p:Int) ∣ ((1:Nat):Int) from h)
    have := Nat.le_of_dvd (by decide) t
    have := hp.gt
    omega
  | succ n ih => rw [Int.pow_succ]; exact hp.mul _ _ ih hx

theorem chart_infinity {p : Nat} (hp : PrimeLaws p) (l a b : Int)
    (hl : ¬ (p:Int) ∣ l) (ha : ¬ (p:Int) ∣ a) (hb : (p:Int) ∣ b) (cs : List Int) :
    ¬ (p:Int) ∣ hom l a b cs := by
  induction cs with
  | nil => exact hl
  | cons c cs ih =>
    rw [hom, Int.pow_succ, Int.dvd_add_right (Int.dvd_mul_of_dvd_right
      (Int.dvd_mul_of_dvd_right hb))]
    exact hp.mul _ _ ha ih

theorem chart_finite (p l a b x : Int) (hx : p ∣ a-b*x) (cs : List Int) :
    p ∣ hom l a b cs - b^cs.length * hom l x 1 cs := by
  induction cs with
  | nil => simp [hom]
  | cons c cs ih =>
    have t := Int.dvd_add (Int.dvd_mul_of_dvd_right (b := a) ih)
      (Int.dvd_mul_of_dvd_left (c := b^cs.length * hom l x 1 cs) hx)
    simp only [hom, List.length_cons, Int.pow_succ, Int.one_pow]
    rw [show c*(b^cs.length*b) + a*hom l a b cs -
      b^cs.length*b*(c*(1*1)+x*hom l x 1 cs) =
      a*(hom l a b cs-b^cs.length*hom l x 1 cs) + (a-b*x)*(b^cs.length*hom l x 1 cs) by grind]
    exact t

theorem two_chart {p : Nat} (hp : PrimeLaws p) (P : Pencil)
    (hl : ¬ (p:Int) ∣ P.lc) (hf : ∀ x : Int, ¬ (p:Int) ∣ hom P.lc x 1 P.low)
    (q : Rat) : P.eval q ≠ 0 := by
  intro hz
  have hq : (q.num:Rat) / (q.den:Rat) = q := by
    simpa only [Rat.divInt_eq_div, Rat.intCast_natCast] using Rat.num_divInt_den q
  have t := homogenize P.lc q.num q.den (by simpa using q.den_nz) P.low
  unfold Pencil.eval at hz
  rw [Rat.intCast_natCast, hq, hz, Rat.mul_zero] at t
  have ht := Rat.intCast_eq_zero_iff.mp t
  by_cases hb : (p:Int) ∣ (q.den:Int)
  · have ha : ¬ (p:Int) ∣ q.num := by
      intro ha
      have h := Int.natAbs_dvd_natAbs.mpr ha
      rw [Int.natAbs_natCast] at h
      have u := Nat.dvd_gcd h (Int.natCast_dvd_natCast.mp hb)
      rw [show q.num.natAbs.gcd q.den = 1 from q.reduced] at u
      have := Nat.le_of_dvd (by decide) u
      have := hp.gt
      omega
    exact chart_infinity hp _ _ _ hl ha hb _ (ht.symm ▸ Int.dvd_zero _)
  · obtain ⟨x,hx⟩ := hp.ratio q.num q.den hb
    have hh := chart_finite p P.lc _ _ x hx P.low
    have u := Int.dvd_sub (show (p:Int) ∣ hom P.lc q.num q.den P.low by
      rw [ht]; exact Int.dvd_zero _) hh
    rw [show ∀ s t : Int, s-(s-t) = t by intros; omega] at u
    exact hp.mul _ _ (pow_unit hp _ hb _) (hf x) u

theorem product_chart {p : Nat} (hp : PrimeLaws p) (P : Pencil) (c e : Int)
    (F G H : Int → Int) (hc : ¬ (p:Int) ∣ c) (hl : ¬ (p:Int) ∣ P.lc)
    (hf : ∀ x, ¬ (p:Int) ∣ F x) (hg : ∀ x, ¬ (p:Int) ∣ G x)
    (hh : ∀ x, ¬ (p:Int) ∣ H x)
    (red : ∀ y, (p:Int) ∣ hom P.lc y 1 P.low -
      c*F (e*y)*G (e*y)^((p-1)/2)*H (e*y)^((p-1)/2))
    (x : Rat) : P.eval ((p:Rat)^2*x) ≠ 0 := by
  apply two_chart hp P hl
  intro y hy
  have u := Int.dvd_sub hy (red y)
  rw [show ∀ s t : Int, s-(s-t) = t by intros; omega] at u
  exact hp.mul _ _ (hp.mul _ _ (hp.mul _ _ hc (hf _))
    (pow_unit hp _ (hg _) _)) (pow_unit hp _ (hh _) _) u
end L3

namespace L3.F257
theorem degreeG : exactDegree G 201 252 := by unfold exactDegree; decide +kernel

theorem individual : ∀ x : Fin 257,
    eval F0 x.val ≠ 0 ∧ eval F1 x.val ≠ 0 ∧ eval Fm x.val ≠ 0 := by decide +kernel

theorem inverse257 (b : Int) (hb : ¬ (257:Int) ∣ b) :
    ∃ t : Int, (257:Int) ∣ 1-b*t := by
  have h : ∀ i : Fin 257, i.val = 0 ∨
      (i.val:Int) * (i.val:Int)^255 % 257 = 1 := by decide +kernel
  let i : Fin 257 := ⟨(b%257).toNat,by omega⟩
  have eq : (i.val:Int) = b%257 := by unfold i; simp; omega
  have e := (h i).resolve_left (by rw [Int.dvd_iff_emod_eq_zero] at hb; omega)
  refine ⟨(i.val:Int)^255, ?_⟩
  have u : b * (i.val:Int)^255 % 257 = 1 := by
    rw [Int.mul_emod, ← eq]
    rw [Int.mul_emod] at e
    have t : (i.val:Int) % 257 = i.val := by omega
    rw [t] at e
    exact e
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, u]
  decide

theorem prime257 : PrimeLaws 257 := by
  constructor
  · decide
  · intro a b ha hb hab
    obtain ⟨t,ht⟩ := inverse257 b hb
    have h := Int.dvd_add (Int.dvd_mul_of_dvd_right (b := a) ht)
      (Int.dvd_mul_of_dvd_left (c := t) hab)
    rw [show a*(1-b*t)+a*b*t = a by grind] at h
    exact ha h
  · intro a b hb
    obtain ⟨t,ht⟩ := inverse257 b hb
    refine ⟨a*t, ?_⟩
    rw [show a-b*(a*t) = a*(1-b*t) by grind]
    exact Int.dvd_mul_of_dvd_right ht
end L3.F257
