import Bridge.RelativePrimeCertificate
import Bridge.FirstPresentation
import Bridge.ProcyclicPowerDual

/-!
# Transport of the first layer to the primitive geometric model

The labels differ by the equality p = p^(0+1). The point equivalence
and the signed scalar comparison on Selmer groups already respect this
change. Dualizing transports the integral presentation as well.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 290000
set_option maxRecDepth 8000

namespace ECPoints.RelativeTwist.Prime
open Function Selmer
open Selmer.SwitchRing.Frame
open scoped Fin.CommRing Classical

variable (p : Nat.Primes)
local notation "D" => Fin (p.val ^ (0+1))
local notation "B" => kernel (pow_succ p.val 0)
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Global.NorthBridge.Signed ECPoints.PadicChart Selmer.KummerPreimage
variable (E : WeierstrassCurve ℚ) (χ : Additive GQ →+ Fin p.val)
local notation "β" => raise p χ

open FibreSubgroup Topology ECPoints.Global.NorthBridge
variable (K : Coef.Model p.val p.val)
local notation "C" => K.C
local notation "M" => absoluteModule E p (C)
local notation "H" => absoluteRep E p (C) χ
local notation "L" => rep (B) E p (β)
local notation "S" => absoluteSelWith E p (C) χ
local notation "V" => sel (B) E p (β)

variable [E.IsElliptic]
local notation "W" => selModule E p 0 (β) (model p K)
open ECPoints.Global Selmer.Duality Selmer.Normalize Matrix Selmer.SwitchRing


local notation "T" => SAV.Selmer.QpZp p.val

def fullDual :
    letI := M
    letI := W
    letI := Characters.contragredient p.val K.A (S)
    letI := Characters.contragredient p.val K.A (V)
    ((S) →+ T) ≃ₗ[K.A] ((V) →+ T) :=
  letI := M
  letI := W
  AllPlaces.characters (selEquiv p E χ K) (T)

def Original {d : ℕ} (Y : Matrix (Fin d) (Fin d) K.A) : Prop :=
  letI := M
  letI := Characters.contragredient p.val K.A (S)
  Nonempty (Coker Y ≃ₗ[K.A] ((S) →+ T))

variable (odd : 3 ≤ p.val)

def Realized (ξ : Additive GQ →+ Fin (p.val^(0+1))) {d : ℕ}
    (Y : Matrix (Fin d) (Fin d) K.A) : Prop :=
  ∀ X : RelativeVariety.Model E p 0 ξ,
    letI := X.dualModule (model p K) odd
    Nonempty (Coker Y ≃ₗ[K.A] (X.variety.SelInf ℚ p.val →+ T))

theorem realized {d : ℕ} (Y : Matrix (Fin d) (Fin d) K.A) (h : Original p E χ K Y) :
    Realized p E K odd (β) Y := by
  intro X
  let := M
  let := W
  let := Characters.contragredient p.val K.A (S)
  let := Characters.contragredient p.val K.A (V)
  let := X.dualModule (model p K) odd
  obtain ⟨e⟩ := h
  exact ⟨(e.trans (fullDual p E χ K)).trans (X.dualEquiv (model p K) odd)⟩

theorem realized_reindex (ξ : Additive GQ →+ Fin (p.val^(0+1))) {d : ℕ}
    (Y : Matrix (Fin d) (Fin d) K.A)
    (h : Original p E ((collapse p).toAddMonoidHom.comp ξ) K Y) :
    Realized p E K odd ξ Y := by
  have g := realized p E _ K odd Y h
  have e : raise p ((collapse p).toAddMonoidHom.comp ξ) = ξ :=
    AddMonoidHom.ext fun x => (collapse p).symm_apply_apply (ξ x)
  rw [e] at g
  exact g

end ECPoints.RelativeTwist.Prime

#print axioms ECPoints.RelativeTwist.Prime.realized_reindex
