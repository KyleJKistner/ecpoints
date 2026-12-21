import Bridge.HaarFiniteJetSource

/-!
# Restricting to nonsilent sites and earlier ramification

The support retains all nonsilent sites of the source and the selected
character ramification. If both auxiliary marks are quiet, its definition
uses only the fixed profile and the selected characters.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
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


namespace SwitchSource

variable (S : SwitchSource E χ δ) (u : T → I)

def oldSet : Set Nat.Primes :=
  {q | (q ∈ S.sites ∧ ¬Quiet E p q) ∨ ∃ i, IsRamifiedAt q (δ (u i))}

theorem oldSet_subset : S.oldSet u ⊆ S.sites := by
  rintro q (⟨h, _⟩ | ⟨i, h⟩)
  · exact h
  · exact S.includes (Or.inr (Or.inr ⟨u i, h⟩))

theorem oldSet_finite : (S.oldSet u).Finite := by
  let _ := S.finite
  exact S.sites.toFinite.subset (S.oldSet_subset u)

theorem oldSet_prime : p ∈ S.oldSet u :=
  Or.inl ⟨S.prime, fun h => h.away rfl⟩

theorem oldSet_omitted (q : Nat.Primes) (h : q ∈ S.sites) (ho : q ∉ S.oldSet u) :
    Quiet E p q :=
  Classical.byContradiction fun hn => ho (Or.inl ⟨h, hn⟩)

theorem oldSet_good (q : Nat.Primes) (ho : q ∉ S.oldSet u) :
    Ramification.Good E q := by
  by_cases h : q ∈ S.sites
  · exact (S.oldSet_omitted u q h ho).good
  · exact S.good q h

theorem oldSet_eq (sw : LocalSwitches E χ δ)
    (aux : ∀ q ∈ markedSet S.marks, Quiet E p q) :
    S.oldSet u = {q | (q ∈ (profileOf E p k χ).active ∨ IsBadPrime E p q) ∨
      ∃ i, IsRamifiedAt q (δ (u i))} := by
  ext q
  constructor
  · rintro (⟨h, hn⟩ | h)
    · have ha : q ∈ characterSupport E χ δ ∪ markedSet S.marks := S.support ▸ h
      exact Or.inl (sw.retained E χ δ q (ha.resolve_right (fun hm => hn (aux q hm))) hn)
    · exact Or.inr h
  · rintro ((h | h) | h)
    · exact Or.inl ⟨S.includes (Or.inr (Or.inl h.2.1)), fun hq =>
        h.2.2.ne' (width_zero_of_quiet hq)⟩
    · exact Or.inl ⟨S.includes (Or.inl h), fun hq => (quiet_iff_width_zero.mp hq).1 h⟩
    · exact Or.inr h

theorem oldSet_onto : Function.Surjective (Prime.project (S.oldSet_subset u)) := by
  intro a
  obtain ⟨g, rfl⟩ := π_surjective (S.oldSet u) a
  exact ⟨π S.sites g, π_projection (S.oldSet_subset u) g⟩

abbrev oldAction := NorthBridge.action E p
    (allowed_good E p (S.oldSet_prime u) (S.oldSet_good u))

theorem old_observation (cont : ∀ i, IsLocallyConstant (δ (u i)))
    (wit : InertiaWitnesses E (δ ∘ u)) :
    ∃ obs : GKS (supQ (S.oldSet u)) →* Multiplicative (T → ZMod p.val),
      (∀ g i, (obs (Prime.project (S.oldSet_subset u) g)).toAdd i =
        ((SwitchRing.Frame.Arithmetic.ν S.changeBy g).toAdd (u i)).val) ∧
      IsolatedValues (S.oldAction u) obs := by
  refine S.signed_observation u (S.oldSet_subset u) (S.oldAction u)
    (LinearEquiv.refl (ZMod p.val) (Leaf p)) ?_ cont (fun i _ h => Or.inr ⟨i, h⟩) wit
  intro g x
  exact LinearMap.congr_fun (action_π E p (allowed_good E p (S.oldSet_prime u)
    (S.oldSet_good u)) g) x

end SwitchSource

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.SwitchSource.oldSet_eq
#print axioms ECPoints.Conductor.HaarFinite.SwitchSource.oldSet_onto
#print axioms ECPoints.Conductor.HaarFinite.SwitchSource.old_observation
