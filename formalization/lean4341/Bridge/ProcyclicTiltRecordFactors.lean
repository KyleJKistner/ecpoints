import Bridge.PowerReplacementTame
import Bridge.ProcyclicTiltMarked

/-!
# Exact conductor factorization at a finite ordered set of tame primes
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000

variable {G : Type} [CommGroup G] [Fintype G] {p : Nat.Primes} {m : ℕ}

structure Slots (p : Nat.Primes) (m : ℕ) where
  prime : Fin m → Nat.Primes
  distinct : Function.Injective prime
  away : ∀ i, prime i ≠ p

namespace Slots
variable (L : Slots p m) (hG : IsPGroup p.val G) (φ : MarkedExt G)
local notation "χ₀" => L.part hG φ
local notation "b₀" => L.base hG φ

def part (i : Fin m) : GQ →* G :=
  Replacement.Orientation.conductor.factor (L.prime i) (Tame.read φ.val (L.prime i))
    (read_tame p _ (L.away i) hG _ (marked_lc φ))

def base : GQ →* G := φ.val / ∏ i, L.part hG φ i

theorem continuous_part (i : Fin m) : IsLocallyConstant ((χ₀) i) :=
  Replacement.Orientation.conductor.factor_lc _ _ _

theorem support_part (i : Fin m) :
    Unramified {L.prime i} ((χ₀) i) :=
  Replacement.Orientation.conductor.away _ _ _

theorem reads (i : Fin m) :
    Tame.read ((χ₀) i) (L.prime i) = Tame.read φ.val (L.prime i) :=
  Replacement.Orientation.read_factor _ _ _

theorem continuous_base : IsLocallyConstant (b₀) := by
  refine (marked_lc φ).div ?_
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have h : ∀ᶠ u in 𝓝 g, ∀ i, (χ₀) i u = (χ₀) i g :=
    eventually_all.mpr fun i => (IsLocallyConstant.iff_eventually_eq _).mp
      (L.continuous_part hG φ i) g
  filter_upwards [h] with u hu
  simp only [MonoidHom.finsetProd_apply,hu]

theorem assemble : φ.val = (b₀) * ∏ i, (χ₀) i :=
  (div_mul_cancel _ _).symm

theorem old_clear (i : Fin m) (g : GLoc (L.prime i)) (hg : g ∈ inertia (L.prime i)) :
    (b₀) (North.loc (L.prime i) g) = 1 := by
  rw [base,MonoidHom.div_apply,MonoidHom.finsetProd_apply,
    prod_eq_single_of_mem i (mem_univ _),div_eq_one]
  · exact Replacement.Orientation.inertia_of_read _ _ _ (marked_lc φ) (L.away i) hG rfl g hg
  intro j _ ne
  exact L.support_part hG φ j _ (fun h => ne (L.distinct h.symm)) g hg

theorem elsewhere {q : Nat.Primes} (hq : q ∉ Set.range L.prime)
    (g : GLoc q) (hg : g ∈ inertia q) :
    (b₀) (North.loc q g) = φ.val (North.loc q g) := by
  rw [base,MonoidHom.div_apply,MonoidHom.finsetProd_apply,prod_eq_one,div_one]
  exact fun i _ => L.support_part hG φ i _ (fun h => hq ⟨i,h.symm⟩) g hg

end Slots

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.Slots.assemble
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.Slots.reads
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.Slots.old_clear
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.Slots.elsewhere
