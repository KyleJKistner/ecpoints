import Bridge.CommonHistoryComparison

/-!
# An unconditional pointwise test in terms of the actual inertia amplitudes
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 9000
set_option maxErrors 6

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open ECPoints.Global.RelativeVariety Residues
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Curve
open Selmer Selmer.Primitive Selmer.ContinuousFibre Selmer.ResidualRows
open Selmer.Frobenius Selmer.ProjectiveTables
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Selmer.Normalize Matrix DualNumber TrivSqZeroExt
open Function Module Filter Topology
open ECPoints.Global.Prime.Excision
open scoped Classical Fin.CommRing ECPoints.Tate Selmer.Pairing

variable {p : Nat.Primes} {k d m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}

open ECPoints.Global.Prime
open ECPoints.Global.Prime.Excision.Marked.FieldModel
open ECPoints.PrimePowerSwitch


def inertiaValue (φ : ProfileChar p k) (v : Nat.Primes) : ZMod p.val :=
  (reducedCharacter φ (North.loc v (North.tau v))).toAdd

def orientedRead {s : Set Nat.Primes}
    {R : Type} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
    (c : Cochain (form R) (GKS (supQ s)) (Fin d)) (φ : ProfileChar p k)
    (left right : Nat.Primes) : Matrix (Fin d) (Fin d) R :=
  (algebraMap (ZMod p) R (-inertiaValue φ right) • c.value (History.frobenius s right) -
    algebraMap (ZMod p) R (inertiaValue φ left) • c.value (History.frobenius s left))ᵀ

namespace RetainedSites.Pair.Cut

attribute [local instance] SwitchSource.finite
variable {S : SwitchSource E χ δ} {B : RetainedSites S} {Q : B.Pair} (P : Q.Cut)
  (K : Coef.Model p.val (p.val ^ (k+1)))
  (odd : 2 < p.val) (hm : 0 < m)
  (b : Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
  {Δ : Matrix (Fin d) (Fin d) (Frame.B K.C m I)}
  (Y : S.Framed K odd hm b Δ)
  {R : Type} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  (σ : R →ₐ[ZMod p] ZMod p)
  (u : I → R[ε]) (sq : ∀ j, u j ^ 2 = 0) (ch : (p.val : R[ε]) = 0)
  (neg : ∀ i, star (u i).fst = -(u i).fst)
  (supp : SwitchInput.Supported E p (S.fieldInput B.aux) u P.support)
  (ord : ((p.val ^ (k+1) : ℕ) : R[ε]) = 0)

local notation "G" => Higher.diagram E p k S.prime S.good K S.baseline S.lc S.marks S.quiet
local notation "A" => Higher.matrix E p k S.prime S.good K S.baseline
local notation "D" => Higher.multiplier E p k S.prime S.good K
local notation "F" => Higher.fixedDiagram E p k S.prime S.good K S.baseline S.lc S.marks
  S.quiet m S.changeBy S.cont S.fixed
local notation "b₀" => CommonHistory.frame E p k (decode p k χ) S.baseline S.original S.prime
  S.good K S.lc S.marks S.quiet odd (fun _ h => h) b

local notation "a₀" => P.prefixAction K σ u sq ch neg supp
local notation "J" => P.sites

variable [Finite R] [FiniteDimensional (ZMod p) R] {l : ℕ}
  (nil : RingHom.ker σ.toRingHom ^ (l+1) = ⊥)
  (i : I) (eps : u i = ε) (other : ∀ j, j ≠ i → (u j).snd = 0)


local notation "h₀" => RetainedSites.Pair.Cut.history_short P K

open CommonHistory

variable (ψ : North.GQ →* R) (hψ : SwitchInput.rawWeight E p (S.fieldInput B.aux) u sq ch = ψ)
  (W : Source E p P.support (CommonHistory.tests E p k (decode p k χ)) ψ)
  (x : W.Lift σ (fun i => (b i).val)) {T : Type} [Group T]
  (rec₀ : Recording (W.table odd P.sites.old x.x) T)

local notation "y" => P.moved K σ u sq ch neg supp odd nil ψ hψ W x


include Y neg supp nil eps other hψ in
theorem primes_iff
    (H : PrimitivePair E (δ i) Q.left Q.right)
    (Z : Matrix (Fin d) (Fin d) R)
    (high : ∀ a b, Z a b ∈ RingHom.ker σ.toRingHom ^ l) :
    Δ.map (Read.scalarMap (K.C.residue hm) u sq ord) = Pairing.deform 0 Z ↔
      orientedRead (W.table odd P.sites.old x.x) (δ i) Q.left Q.right = Z := by
  obtain ⟨e⟩ := Q.marking_exists i H
  let _ := P.finite.fintype
  have path := P.jet_comparison K odd hm b Y σ u sq ch neg supp ord nil i eps other e (y).x
    (P.common_basis K σ u sq ch neg supp odd nil ψ hψ b W x)
    (P.common_reps K σ u sq ch neg supp odd nil ψ hψ b W x)
  have eq := P.common_target K σ u sq ch neg supp odd nil ψ hψ W x e.embedding
  have left : (weights p e.embedding (J).marks.q₀).val = inertiaValue (δ i) Q.left := e.weight₀
  have right : (weights p e.embedding (J).marks.q₁).val = -inertiaValue (δ i) Q.right := e.weight₁
  rw [History.difference,left,right] at eq
  exact (Joined.top path nil Z high).trans (congrArg (· = Z) eq).to_iff

end RetainedSites.Pair.Cut
end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.primes_iff
