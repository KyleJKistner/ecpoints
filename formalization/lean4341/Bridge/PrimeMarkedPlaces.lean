import Bridge.PrimeMarkedExtras

/-!
# All arithmetic places and marked roots of the mixed calculation

The input is a finite quotient that records the specified Kummer
coordinates. There are no assumed local value groups, residue fields,
inertia tests or roots. The recording field supplies each of them.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.Marked
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp
variable {s t : Set Nat.Primes} {p : Nat.Primes}


open ECPoints.Global.NorthBridge Selmer.KummerAction
open Selmer.CochainLift Selmer.ActionSwitch
variable {Γ F : Type} [Field F] [Group Γ]
  {π : GKS (supQ s) →* Γ} {D : Roots (ZMod p) F} {L : Γ →* (F →+* F)}

open NumberField
namespace FieldModel
variable {q : Nat.Primes}

variable {M : Marks s} {old : Finset s}

/-- The finite record contains the indicated auxiliary coordinates. -/
structure Packet (π : GKS (supQ s) →* Γ) (p : Nat.Primes) (M : Marks s)
    (old : Finset s) where
  onto : Surjective π
  lc : LC₁ (𝓝) π
  captured : (quotient π).ker ≤ kernel p M old
  apart : ∀ v : old, v.val ≠ M.q₀ ∧ v.val ≠ M.q₁
  split : ∀ v, selected M old v → p.val ∣ v.val.val - 1

theorem coprime {a b : s} (h : a ≠ b) : a.val.val.Coprime b.val.val :=
  (Nat.coprime_primes a.val.property b.val.property).mpr fun e =>
    h (Subtype.ext (Subtype.ext e))

theorem captured_of_recover (hp : p ∈ s)
    (recover : ∀ g, π g = 1 → auxiliary M old hp g = 1) :
    (quotient π).ker ≤ kernel p M old := by
  rw [← auxiliary_ker M old hp]
  exact fun _ h => MonoidHom.mem_ker.mpr (recover _ (MonoidHom.mem_ker.mp h))

namespace Packet
variable (P : Packet π p M old)

abbrev model := choose π P.onto P.lc

include P in
theorem contains (g : GQ) (h : π (Detection.pi s g) = 1) :
    Detection.bottom g ∈ kernel p M old :=
  P.captured (MonoidHom.mem_ker.mpr h)

include P in
theorem mu (g : GQ) (h : π (Detection.pi s g) = 1) :
    g (tateRoot p.val) = tateRoot p.val :=
  ((mem_kernel p M old _).mp (P.contains g h)).1.1.1

include P in
theorem fixes_root (v : s) (hv : selected M old v) (g : GQ)
    (h : π (Detection.pi s g) = 1) : g (radical p v.val) = radical p v.val :=
  ((mem_kernel p M old _).mp (P.contains g h)).2 ⟨v,hv⟩

include P in
theorem fixes_mark (v : s) (hv : v = M.q₀ ∨ v = M.q₁) (g : GQ)
    (h : π (Detection.pi s g) = 1) :
    g (tateRoot v.val.val) = tateRoot v.val.val := by
  have he := (mem_kernel p M old _).mp (P.contains g h)
  rcases hv with rfl | rfl
  · exact he.1.1.2
  · exact he.1.2

abbrev roots := P.model.rootsOfUnity P.mu

abbrev realize : Realization π P.roots P.model.action := P.model.realization P.mu

def primeRoot (v : s) (hv : selected M old v) : Radical P.roots v.val.val where
  α := P.model.element (P.fixes_root v hv)
  power := by
    apply (inclAlg P.model.K).injective
    rw [map_pow,Model.element_apply,map_natCast]
    exact root_prime p v.val
  hn := Nat.cast_ne_zero.mpr v.val.property.ne_zero

def marking (v : s) (hv : v = M.q₀ ∨ v = M.q₁) : MarkedRoot P.roots v.val.val where
  x := P.model.element (P.fixes_mark v hv)
  power := by
    apply (inclAlg P.model.K).injective
    rw [map_pow,Model.element_apply,tateRoot_pow,map_one]
  ne := by
    intro h
    have eq := congrArg (inclAlg P.model.K) h
    rw [Model.element_apply,map_one] at eq
    exact (isPrimitiveRoot_tateRoot v.val.val).ne_one v.val.property.one_lt eq
  radical := P.primeRoot v (Or.inr hv)

variable (e : Embeddings) [Finite Γ]
local notation "A" => quotientSites e M π

def places : KummerAction.Places P.roots P.model.action (A) old where
  prime v := v.val.val
  apart := P.apart
  distinct _ _ _ h := coprime h
  site v hv := P.realize.site e M P.lc v (P.split v hv)
  integral v hv := P.model.integral P.mu e M P.lc v (P.split v hv)
  value v hv := P.model.localValue P.mu e M P.lc v (P.split v hv)
  finite _ _ := inferInstanceAs (Finite (MonoidHom.range _))
  faithful v _ := P.model.restriction_faithful e M v
  radical v := P.primeRoot _ (Or.inl v.property)

def marks : MarkedRoots (P.places e) where
  first := P.marking M.q₀ (Or.inl rfl)
  second := P.marking M.q₁ (Or.inr rfl)
  coprime := coprime M.distinct

theorem first_prime :
    (((P.marks e).pair (localSource p e M π P.lc) (.id (ZMod p))).first.q) = M.q₀.val.val :=
  ((P.places e).site _ (Or.inr (Or.inl rfl))).qeq.symm

theorem second_prime :
    (((P.marks e).pair (localSource p e M π P.lc) (.id (ZMod p))).second.q) = M.q₁.val.val :=
  ((P.places e).site _ (Or.inr (Or.inr rfl))).qeq.symm

end Packet
end FieldModel
end ECPoints.Global.Prime.Excision.Marked

#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Packet.places
#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Packet.marks
#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Packet.first_prime
