import Bridge.ProcyclicInertiaGeneration
import Bridge.PowerLocalTameCyclFactor
import Bridge.PowerReplacementGenerator

/-!
# Detecting the residue character by tame inertia

For an abelian character with values in the additive prime field,
one nonzero value at inertia forces the distinguished tame generator
to have nonzero value. Its order then forces the split congruence.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement
open scoped Classical

theorem inertia_ext {A : Type} [CommGroup A] (f g : GQ →* A)
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g)
    (agree : ∀ q, ∀ i ∈ inertia q, f (loc q i) = g (loc q i)) :
    f = g := by
  have hb : (f / g).range ≤ ⊥ := by
    rw [InertiaGeneration.range_eq _ (hf.div hg)]
    refine iSup_le fun q => ?_
    rintro _ ⟨i, hi, rfl⟩
    exact Subgroup.mem_bot.mpr (div_eq_one.mpr (agree q i hi))
  apply MonoidHom.ext
  intro x
  exact div_eq_one.mp (Subgroup.mem_bot.mp (hb ⟨x, rfl⟩))

variable {p q : Nat.Primes}
local notation "C" => Multiplicative (ZMod p.val)

theorem residue_pgroup (p : Nat.Primes) : IsPGroup p.val (Multiplicative (ZMod p.val)) := by
  apply IsPGroup.of_card (n := 1)
  rw [pow_one, Nat.card_eq_fintype_card]
  exact (Fintype.card_congr (Multiplicative.toAdd : Multiplicative (ZMod p.val) ≃
    ZMod p.val)).trans (ZMod.card p.val)

theorem tame_ext (hne : q ≠ p) (f g : GQ →* (C))
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g)
    (agree : f (loc q (tau q)) = g (loc q (tau q))) :
    ∀ i ∈ inertia q, f (loc q i) = g (loc q i) := by
  obtain ⟨a, ha, _⟩ := TameCycl.factor p q hne (residue_pgroup p) f hf
  obtain ⟨b, hb, _⟩ := TameCycl.factor p q hne (residue_pgroup p) g hg
  have h : a = b :=
    (MonoidHom.eq_iff_eq_on_generator (Orientation.north.spans q) a b).mpr
      ((ha _ (tau_mem q)).trans (agree.trans (hb _ (tau_mem q)).symm))
  intro i hi
  rw [← ha i hi, h, hb i hi]

theorem tame_ne (hne : q ≠ p) (f : GQ →* (C)) (hf : IsLocallyConstant f)
    (active : ∃ i ∈ inertia q, f (loc q i) ≠ 1) :
    (f (loc q (tau q))).toAdd ≠ 0 := by
  intro hz
  obtain ⟨i, hi, hh⟩ := active
  exact hh (tame_ext hne f 1 hf IsLocallyConstant.one
    (Multiplicative.toAdd.injective hz) i hi)

theorem tame_split (hne : q ≠ p) (f : GQ →* (C)) (hf : IsLocallyConstant f)
    (active : ∃ i ∈ inertia q, f (loc q i) ≠ 1) :
    p.val ∣ q.val - 1 := by
  obtain ⟨a, ha, _⟩ := TameCycl.factor p q hne (residue_pgroup p) f hf
  have he : f (loc q (tau q)) ^ (q.val - 1) = 1 := by
    rw [← ha _ (tau_mem q), ← map_pow]
    change a ((Orientation.north.gen q) ^ (q.val - 1)) = 1
    rw [← Orientation.north.order q, pow_orderOf_eq_one, map_one]
  have hz := congrArg Multiplicative.toAdd he
  rw [toAdd_pow, nsmul_eq_mul] at hz
  have hn : ((q.val - 1 : ℕ) : ZMod p.val) = 0 :=
    (mul_eq_zero.mp hz).resolve_right (tame_ne hne f hf active)
  exact (ZMod.natCast_eq_zero_iff _ _).mp hn

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.inertia_ext
#print axioms ECPoints.Conductor.HaarFinite.tame_ext
#print axioms ECPoints.Conductor.HaarFinite.tame_split
