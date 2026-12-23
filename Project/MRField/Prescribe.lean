import MRField.LocalRoot

/-!
# Prescribing Kummer readings by duality

Any multiplicative functional on the multiplicative group Lˣ
annihilating n-th powers is the Kummer evaluation at one Galois
element. This also permits simultaneous prescriptions on arbitrarily
many uniformizers.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Symbols
open Local Prime.PIT Place
open CFT.Kummer
variable {L : IntermediateField ℚ ℂ} [NumberField L] {p n : ℕ}
  [Fact p.Prime] [NeZero n] {ζ : L} {ι : qbar →+* Qpbar p} {σ : GK L}

theorem prescribe (hζ : IsPrimitiveRoot ζ n) (f : Lˣ →* qbar)
    (hf : ∀ a, f a ^ n = 1) :
    ∃ g : GK L, ∀ a, Kummer.symbol hζ a g = f a := by
  let U := Ray.powers Lˣ n
  let A := Lˣ ⧸ U
  let q := QuotientGroup.mk' U
  have hA : ∀ a : A, 0 < orderOf a := by
    intro a
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective U a
    have h : q b ^ n = 1 := by
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr ⟨b,rfl⟩
    exact Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one h) (NeZero.pos n)
  let e := QuotientGroup.lift U (Kummer.symbol hζ) (by
    rintro _ ⟨a,rfl⟩
    change Kummer.symbol hζ (a^n) = 1
    rw [map_pow,symbol_pow])
  let y := QuotientGroup.lift U f (by
    rintro _ ⟨a,rfl⟩
    change f (a^n) = 1
    rw [map_pow,hf])
  have hy (a : A) (h : ∀ g, e a g = 1) : y a = 1 := by
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective U a
    have he : Kummer.symbol hζ b = 1 := CFT.Char.ext h
    obtain ⟨c,hc⟩ := (symbol_eq_one hζ b).mp he
    change f b = 1
    rw [← hc,map_pow,hf]
  obtain ⟨g,hg⟩ := CFT.simultaneous hA e
    ⟨Set.univ,isCompact_univ,fun x => ⟨x,Set.mem_univ _,fun _ => rfl⟩⟩ y hy
  exact ⟨g,fun a => hg (q a)⟩

variable {I : Type} [Fintype I]

def valTest (w : I → FinPlace L) (y : I → rootsOfUnity n qbar) : Lˣ →* (↥qbar)ˣ where
  toFun a := ∏ i, (y i).val ^ ((w i).ord ((w i).place.algebraUnits a))
  map_one' := by simp
  map_mul' a b := by simp only [map_mul,FinPlace.ord_mul,zpow_add,Finset.prod_mul_distrib]

theorem valTest_pow (w : I → FinPlace L) (y : I → rootsOfUnity n qbar) (a : Lˣ) :
    valTest w y a ^ n = 1 := by
  change (∏ i, (y i).val ^ ((w i).ord ((w i).place.algebraUnits a))) ^ n = 1
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,
    (show (y i).val ^ n = 1 from (y i).prop),one_zpow]

theorem readings (hζ : IsPrimitiveRoot ζ n) (w : I → FinPlace L) (y : I → rootsOfUnity n qbar) :
    ∃ g : GK L, ∀ a, Kummer.symbol hζ a g = (valTest w y a : qbar) := by
  apply prescribe hζ ((Units.coeHom _).comp (valTest w y))
  intro a
  exact congrArg Units.val (valTest_pow w y a)

end Symbols
end MRField
#print axioms MRField.Symbols.readings
