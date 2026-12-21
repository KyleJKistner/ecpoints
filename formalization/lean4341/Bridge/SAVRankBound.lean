import Bridge.AdicRank
import Bridge.SAVGeneration

/-!
# Bounding the rank of a geometric twist

Combine the p-adic generator estimate with the arithmetic rank equality
from the OpenAI corank theorem. This bound uses any supplied cyclotomic
module structure on the character group.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7500
namespace ECPoints.Global.Characters
open SAV Adic ECPoints.PrimePowerSwitch

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [AddCommGroup A]

theorem padic_separated (prim : ∀ x : A, ∃ n : ℕ, p ^ n • x = 0) :
    Separates (p : ℤ_[p]) (A →+ SAV.Selmer.QpZp p) := by
  intro f hf
  apply DFunLike.ext
  intro x
  obtain ⟨n,hn⟩ := prim x
  obtain ⟨g,hg⟩ := (reduce_zero _ _ _).mp (hf n)
  rw [← Nat.cast_pow,Nat.cast_smul_eq_nsmul] at hg
  rw [hg]
  change p ^ n • g x = 0
  rw [← map_nsmul,hn,map_zero]

variable {k : Type} [Field k] [NumberField k] (B : AbVar k)
  (L : Type) [Field L] [Algebra k L] [NumberField L]
  (a : ℕ) (K : Coef.Model p (p^(a+1)))
  [Module K.A (B.SelInf L p →+ SAV.Selmer.QpZp p)]
local notation "X" => (B.SelInf L p →+ SAV.Selmer.QpZp p)

theorem rank_bound [Module (ZMod p) ((X) ⧸ tangent K.C (X))] :
    (Module.rank ℤ (B.Point L)).toNat ≤
      Nat.totient (p^(a+1)) * Module.finrank (ZMod p) ((X) ⧸ tangent K.C (X)) := by
  obtain ⟨_,prim,⟨κ,hκ,_⟩,⟨ρ,hρ,_⟩,result⟩ := SAV.cor10 k B L p
  have he : SAV.Selmer.corank p (B.SelInf L p) = Module.rank ℤ (B.Point L) :=
    (result κ ρ hκ hρ).2.2.2.1
  rw [← he]
  have : Finite ((X) ⧸ tangent K.C (X)) :=
    finite_tangent K.C (finite_reduction p a K (X)
      (finite_chars p _ (finite_torsion B L p)))
  have ram := ramification_power K.C ((Nat.irreducible_iff_nat_prime p).mpr hp.out)
    (rfl : p^(a+1) = p^(a+1)) K.primitive 1
  rw [mul_one,pow_one] at ram
  exact padic_rank K.C (padic_separated p prim) _ (ram.symm.dvd)

end ECPoints.Global.Characters

#print axioms ECPoints.Global.Characters.rank_bound
