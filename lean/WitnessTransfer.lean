import ChebotarevWitness257

namespace L3.F257

def res (z : Int) := (z%257).toNat
def reduce (l : Int) (cs : List Int) : Poly := cs.map res ++ [res l]

theorem res_eq (z : Int) : (res z : Int) = z%257 := by unfold res; omega

theorem horner_mod (l x : Int) (cs : List Int) :
    (eval (reduce l cs) (res x) : Int) = hom l x 1 cs % 257 := by
  induction cs with
  | nil =>
    change (((res l + res x * 0)%257 : Nat) : Int) = l%257
    rw [Int.natCast_emod, Nat.mul_zero, Nat.add_zero, res_eq]
    omega
  | cons c cs ih =>
    change (((res c + res x * eval (reduce l cs) (res x))%257 : Nat) : Int) =
      hom l x 1 (c::cs) % 257
    rw [Int.natCast_emod, Int.natCast_add, Int.natCast_mul, res_eq, res_eq, ih,
        hom, Int.one_pow, Int.mul_one]
    rw [Int.add_emod c, Int.mul_emod x, Int.add_emod_emod]
    rfl

/-- The two-chart criterion applies to every integral lift, including
negative coefficients and denominators divisible by the witness prime. -/
theorem lift_nonzero (P : Pencil) (f : Poly) (lc : Nat)
    (coeff : reduce P.lc P.low = f) (deg : exactDegree f 67 lc)
    (free : ∀ x : Fin 257, eval f x.val ≠ 0) (q : Rat) : P.eval q ≠ 0 := by
  apply two_chart prime257 P
  · have h := deg.2.1
    rw [← coeff, reduce] at h
    simp at h
    have := deg.2.2.1
    rw [Int.dvd_iff_emod_eq_zero]
    unfold res at h
    omega
  · intro x
    rw [Int.dvd_iff_emod_eq_zero, show ((257:Nat):Int) = 257 by rfl, ← horner_mod, coeff]
    have h := free ⟨res x, by unfold res; omega⟩
    exact fun hz => h (Int.ofNat_eq_zero.mp hz)

theorem base_nonzero (P₀ P₁ Pₘ : Pencil)
    (h₀ : reduce P₀.lc P₀.low = F0) (h₁ : reduce P₁.lc P₁.low = F1)
    (hₘ : reduce Pₘ.lc Pₘ.low = Fm) (x : Rat) :
    P₀.eval x ≠ 0 ∧ P₁.eval x ≠ 0 ∧ Pₘ.eval x ≠ 0 :=
  ⟨lift_nonzero _ _ _ h₀ degrees.1 (fun i => (individual i).1) x,
   lift_nonzero _ _ _ h₁ degrees.2.1 (fun i => (individual i).2.1) x,
   lift_nonzero _ _ _ hₘ degrees.2.2 (fun i => (individual i).2.2) x⟩

end L3.F257
