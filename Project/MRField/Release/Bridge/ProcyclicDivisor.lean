import MRField.Release.Bridge.ProcyclicGlobal

/-!
# Divisors and the ordinary class number

A single element realizes an arbitrary finite integral divisor times
the class number. Separate the p-part, and absorb an inverse of the
remaining factor modulo p into the element. The resulting multiplier
has the form p^m d, where d = 1 modulo p. No hypothesis on the
p-part of the class group or on roots of unity in the base is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4600
namespace ECPoints.Global.Procyclic
open OAI.NumberTheory.Transcendence Arith

section Divisors
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

/-- Additive valuation on a global unit (nonzero field element). -/
def valuation (v : FinPlace F) (a : Fˣ) : ℤ :=
  v.ord ((Place.fin v).algebraUnits a)

theorem valuation_pow (v : FinPlace F) (a : Fˣ) (n : ℕ) :
    valuation v (a ^ n) = (n : ℤ) * valuation v a := by
  rw [valuation,map_pow,v.ord_pow,valuation]

theorem valuation_map (i : F →+* L) (w : FinPlace L) (a : Fˣ) :
    valuation w (Units.map i.toMonoidHom a) =
      (w.relE i : ℤ) * valuation (w.comap i) a := by
  have h : (Place.fin w).comap i = Place.fin (w.comap i) := rfl
  unfold valuation
  rw [← Place.mapUnits_algebraUnits h, FinPlace.ord_mapUnits h]

theorem valuation_iff (v : FinPlace F) (a : Fˣ) (n : ℤ) :
    valuation v a = n ↔ v.abv a = v.step ^ (-n) := by
  rw [valuation, v.ord_eq_iff, Place.coe_algebraUnits, Place.norm_algebraMap]
  rfl

/-- The class number works simultaneously at all finite places. -/
theorem realize_multiple (D : FinPlace F → ℤ) (fin : {v | D v ≠ 0}.Finite) :
    ∃ a : Fˣ, ∀ v, valuation v a = NumberField.classNumber F * D v := by
  let u : ∀ v : FinPlace F, (Place.fin v).Completionˣ := fun v => v.uniformizer ^ D v
  have fu : {v | u v ≠ 1}.Finite := by
    refine fin.subset (fun v hv he => ?_)
    change D v = 0 at he
    exact hv (by simp [u,he])
  obtain ⟨a,ha⟩ := match_units
    (Idele.clearsPow_classNumber (Arith.places F ∅)) u fu
  refine ⟨a, fun v => ?_⟩
  have h := ha v (Set.notMem_empty _)
  rw [← norm_pow, ← Units.val_pow_eq_pow_val, v.norm_eq, v.ord_pow] at h
  simpa only [u,v.ord_zpow,v.ord_uniformizer,mul_one] using
    (valuation_iff v a _).mpr h

/-- Realize the class group obstruction with a multiplier congruent
to one after cancelling a power of p. -/
theorem realize_power (p : ℕ) [Fact p.Prime] (D : FinPlace F → ℤ)
    (fin : {v | D v ≠ 0}.Finite) :
    ∃ (m d : ℕ) (u : Fˣ), (d : ZMod p) = 1 ∧
      ∀ v, valuation v u = ((p^m : ℕ) : ℤ) * (d * D v) := by
  obtain ⟨m,d,hd,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (NumberField.classNumber_ne_zero F) p (Nat.Prime.ne_one Fact.out)
  have nz : (d : ZMod p) ≠ 0 := fun h => hd ((ZMod.natCast_eq_zero_iff d p).mp h)
  let i := (d : ZMod p)⁻¹
  obtain ⟨a,ha⟩ := realize_multiple D fin
  refine ⟨m,d*i.val,a^i.val,?_,fun v => ?_⟩
  · rw [Nat.cast_mul,ZMod.natCast_zmod_val]
    exact mul_inv_cancel₀ nz
  · rw [valuation_pow,ha,e,Nat.cast_mul,Nat.cast_mul]
    ring

end Divisors
end ECPoints.Global.Procyclic
#print axioms ECPoints.Global.Procyclic.realize_power
