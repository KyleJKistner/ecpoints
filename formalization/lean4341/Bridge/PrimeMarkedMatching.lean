import Bridge.PrimeMarkedPlaces

/-!
# Matching at every retained active prime

It suffices to prescribe equality on the single recorded arithmetic
Frobenius. The archivable witness uses its rational prime as the same
positive exponent on both roots of unity. This includes the prime p.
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

namespace Packet
variable (P : Packet π p M old) (e : Embeddings)
local notation "A" => quotientSites e M π

private lemma away {v w : s} (h : v ≠ w) : ¬v.val.val ∣ w.val.val :=
  fun hn => h (Subtype.ext (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq v.val.property w.val.property).mp hn)))

theorem inert_root {v w : s} (h : v ≠ w) (x : P.model.K) (hx : x^w.val.val = 1)
    (g : (A).D v) (hg : g ∈ (A).inertia v) :
    P.model.action ((A).loc v g) x = x := by
  obtain ⟨a,ha,rfl⟩ := Subgroup.mem_map.mp hg
  apply (P.realize.embedding e v).injective
  exact (P.realize.local_action e v a x).trans (North.inertia_root v.val ha
    (by erw [← map_pow (P.realize.embedding e v),hx,map_one]; rfl) (away h))

theorem frob_root {v w : s} (h : v ≠ w) (x : P.model.K) (hx : x^w.val.val = 1) :
    P.model.action ((A).σ v) x = x^v.val.val := by
  apply (P.realize.embedding e v).injective
  rw [map_pow]
  exact (P.realize.local_action e v (North.frob v.val) x).trans
    ((North.froben_frob v.val).root_action (by erw [← map_pow (P.realize.embedding e v),hx,map_one]; rfl) (away h))

variable [Finite Γ]

def matchAt (v : s) (hl : v ≠ M.q₀) (hr : v ≠ M.q₁)
    (eq : (P.marks e).right.ψ ((A).σ v) = (P.marks e).left.ψ ((A).σ v)) :
    (P.marks e).MatchAt v where
  r := v.val.val
  gen := generates e M P.lc _
  inert₀ := P.inert_root e hl _ (P.marks e).first.power
  inert₁ := P.inert_root e hr _ (P.marks e).second.power
  fr₀ := P.frob_root e hl _ (P.marks e).first.power
  fr₁ := P.frob_root e hr _ (P.marks e).second.power
  value := (P.marks e).left.ψ ((A).σ v)
  match₀ := (P.marks e).first.digit _ _ (P.frob_root e hl _ (P.marks e).first.power)
  match₁ := by
    rw [← eq]
    exact (P.marks e).second.digit _ _ (P.frob_root e hr _ (P.marks e).second.power)

omit [Finite Γ] in
theorem coordinate (v : s) (hv : v = M.q₀ ∨ v = M.q₁)
    (a : North.GQ) (he : e v.val = Marked.embedding v.val a) (g : North.GQ) :
    ((P.marking v hv).η (P.realize.site e M P.lc v (P.split v (Or.inr hv)))).ψ
      (π (NorthBridge.π s g)) =
      ZMod.finEquiv p (Mark.eta (P.split v (Or.inr hv)) (orientation p a) (.ofMul g)) := by
  apply actual_eta (P.split v (Or.inr hv)) P.realize.j P.realize.dp P.realize.hu a
    (P.marking v hv) (P.realize.site e M P.lc v (P.split v (Or.inr hv))) (RingHom.id _)
  · intro x
    change North.small v.val (e v.val (P.realize.j x.val)) = _
    rw [he]
  · exact P.realize.act (absolute g) _

theorem left (a : North.GQ) (he : e M.q₀.val = Marked.embedding M.q₀.val a)
    (g : North.GQ) :
    (P.marks e).left.ψ (π (NorthBridge.π s g)) =
      ZMod.finEquiv p (Mark.eta (P.split M.q₀ (Or.inr (Or.inl rfl)))
        (orientation p a) (.ofMul g)) :=
  P.coordinate e M.q₀ (Or.inl rfl) a he g

theorem right (a : North.GQ) (he : e M.q₁.val = Marked.embedding M.q₁.val a)
    (g : North.GQ) :
    (P.marks e).right.ψ (π (NorthBridge.π s g)) =
      ZMod.finEquiv p (Mark.eta (P.split M.q₁ (Or.inr (Or.inr rfl)))
        (orientation p a) (.ofMul g)) :=
  P.coordinate e M.q₁ (Or.inr rfl) a he g

end Packet
end FieldModel
end ECPoints.Global.Prime.Excision.Marked

#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Packet.matchAt
#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Packet.left
#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Packet.right
