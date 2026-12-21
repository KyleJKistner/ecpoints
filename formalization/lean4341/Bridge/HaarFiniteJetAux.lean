import Bridge.HaarFiniteJetSet

/-!
# Auxiliary sites with trivial switch values

The two extra sites required by the prefix diagram can be chosen
outside the entire ramification set so that every switch is trivial
on both Frobenius elements. They remain available even for the first
step, when the earlier prime set is empty.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Statement ECPoints.Curve
open ECPoints.Global ECPoints.Global.RelativeVariety Residues ECPoints.Global.NorthBridge
open Selmer Selmer.Primitive ECPoints.PrimePowerSwitch
open scoped Classical Fin.CommRing ECPoints.Tate Topology

variable {p : Nat.Primes} {k : ℕ} {I T : Type}
    {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}


open Selmer.SwitchRing.Frame.Arithmetic

namespace SwitchSource

structure Auxiliary (S : SwitchSource E χ δ) : Prop where
  fresh : ∀ q ∈ markedSet S.marks, q ∉ characterSupport E χ δ
  quiet : ∀ q ∈ markedSet S.marks, Quiet E p q
  vanish : ∀ q ∈ markedSet S.marks, ∀ i, δ i (Frob q) = 1

variable (S : SwitchSource E χ δ)

theorem auxiliary_zero (h : S.Auxiliary) (q : Nat.Primes) (hq : q ∈ markedSet S.marks)
    (i : I) :
    S.changeBy i (.ofMul (Prime.loc point S.sites q (North.frob q))) = 0 :=
  (Higher.factors_loc p k (decode p k (δ i)) (S.changeBy i) (S.actual i)
    q (North.frob q)).trans (decode_zero_of_one _ _ (h.vanish q hq i))

end SwitchSource

variable (E χ δ)
local notation "θ" => (fun i => decode p k (δ i))

theorem source_with_aux [Fintype I] (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
    (hc : IsLocallyConstant χ) (ht : ∀ i, IsLocallyConstant (δ i))
    (h : LocalSwitches E χ δ) : ∃ S : SwitchSource E χ δ, S.Auxiliary := by
  let α : North.GQ →* (I → Multiplicative (ZMod (p.val ^ (k + 1)))) := MonoidHom.pi δ
  have lc : IsLocallyConstant α := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    exact (Filter.eventually_all.mpr (fun i => (IsLocallyConstant.iff_eventually_eq _).mp
      (ht i) g)).mono fun _ h => funext h
  obtain ⟨s, hs, sub, M, he, hq⟩ := append_marks E p odd hi α lc
    (characterSupport_finite E χ δ hc ht) 1 (by decide)
  have hp : p ∈ s := sub (Or.inl (Or.inl rfl))
  have good (q : Nat.Primes) (ho : q ∉ s) : Ramification.Good E q :=
    Classical.byContradiction (fun hn => ho (sub (Or.inl (Or.inr hn))))
  obtain ⟨α, hα, eq⟩ := factors_on (s := s) χ hc
    (fun _ ho hr => ho (sub (Or.inr (Or.inl hr))))
  have rest (i : I) : Higher.Factors p k ((θ) i) s :=
    factors_on (δ i) (ht i) (fun _ ho hr => ho (sub (Or.inr (Or.inr ⟨i, hr⟩))))
  choose ψ lcψ heψ using rest
  let Q : Set s := {v | Quiet E p v.val}
  have fixed : ∀ v ∉ Q, ∀ g, ν ψ ((Prime.sites point M).loc v g) = 1 := by
    intro v hv g
    apply (unchanged _ _).mpr
    intro i
    have hmem : v.val ∈ characterSupport E χ δ := by
      have hs' : v.val ∈ characterSupport E χ δ ∪ markedSet M := he ▸ v.property
      exact hs'.resolve_right (fun hm => hv (hq _ hm).2.1)
    exact (Higher.factors_loc p k ((θ) i) (ψ i) (heψ i) v.val g).trans
      (decode_zero_of_one _ _ (h.fixed i v.val (h.retained E χ δ _ hmem hv) g))
  have h0 : M.q₀ ∈ Q := (hq _ (show M.q₀.val ∈ markedSet M from Or.inl rfl)).2.1
  exact ⟨⟨s, hs.fintype, M, sub, he, good, α, hα, eq, ψ, lcψ, heψ, fixed, h0⟩,
    fun q hq' => (hq q hq').1, fun q hq' => (hq q hq').2.1,
    fun q hq' i => congrFun (hq q hq').2.2.1 i⟩


end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.SwitchSource.auxiliary_zero
#print axioms ECPoints.Conductor.HaarFinite.source_with_aux
