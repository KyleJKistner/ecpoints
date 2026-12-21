import Bridge.CommonHistoryCut

/-!
# Choosing the second label using information fixed before the next draw

A nonempty list of previous switches already supplies a label. A fresh
label can instead be chosen from the baseline or given explicitly as
part of the conditioning data.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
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



structure BaselineLabel (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : ProfileChar p k) where
  q : Nat.Primes
  ramified : IsRamifiedAt q χ
  quiet : Quiet E p q
  split : p.val ∣ q.val - 1

namespace RetainedSites.Pair
variable {S : SwitchSource E χ δ} {B : RetainedSites S} (Q : Pair B)

def previousCut (v : Nat.Primes) (hv : v ∈ B.previous) : Q.Cut where
  previous := B.previous
  includes := Finset.Subset.refl _
  retained _ h := B.keep (B.contains h)
  silent := B.silent
  split := B.split
  fresh₀ := Q.fresh₀
  fresh₁ := Q.fresh₁
  label := v
  different := (B.silent v hv).away
  member := Or.inr hv

def activeCut (v : Nat.Primes) (hp : v ≠ p) (hv : IsBadPrime E p v ∨ IsRamifiedAt v χ)
    (hn : ¬Quiet E p v) : Q.Cut where
  previous := B.previous
  includes := Finset.Subset.refl _
  retained _ h := B.keep (B.contains h)
  silent := B.silent
  split := B.split
  fresh₀ := Q.fresh₀
  fresh₁ := Q.fresh₁
  label := v
  different := hp
  member := Or.inl ⟨S.includes (hv.imp_right Or.inl),hn⟩

def conditionedCut (v : Nat.Primes) (hv : v ∈ S.sites) (quiet : Quiet E p v)
    (split : p.val ∣ v.val - 1) (hl : Q.left ≠ v) (hr : Q.right ≠ v) : Q.Cut where
  previous := insert v B.previous
  includes := Finset.subset_insert _ _
  retained := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|h
    · exact hv
    exact B.keep (B.contains h)
  silent q h := (Finset.mem_insert.mp h).elim (fun he => he.symm ▸ quiet) (B.silent q)
  split q h := (Finset.mem_insert.mp h).elim (fun he => he.symm ▸ split) (B.split q)
  fresh₀ h := (Finset.mem_insert.mp h).elim hl Q.fresh₀
  fresh₁ h := (Finset.mem_insert.mp h).elim hr Q.fresh₁
  label := v
  different := quiet.away
  member := Or.inr (Finset.mem_insert_self _ _)


def baselineCut (L : BaselineLabel E χ) (hl : Q.left ≠ L.q)
    (new : ¬IsRamifiedAt Q.right χ) : Q.Cut :=
  Q.conditionedCut L.q (S.includes (Or.inr (Or.inl L.ramified))) L.quiet L.split hl
    (fun he => new (he.symm ▸ L.ramified))

end RetainedSites.Pair

namespace PairSchedule
variable {A : Type} [Fintype A] {place : A ↪ I} (C : PairSchedule E δ place)
  (r : A → ℕ) (q : A) (S : SwitchSource E χ δ) (aux : S.Auxiliary)

/-- The extra prime is the *left* entry at another position. -/
def otherCut (z : A) (h : q ≠ z) : (C.step r q S aux).Cut :=
  (C.step r q S aux).conditionedCut (C.left (place z))
    (S.includes (Or.inr (Or.inr ⟨place z,(C.clean z).used₀⟩)))
    (C.clean z).quiet₀ (C.clean z).split₀ (C.apart q z h).1.1 (C.apart q z h).2.1

theorem other_support (z : A) (h : q ≠ z) :
    (C.otherCut r q S aux z h).support =
      priorSupport E χ ∅ (insert (C.left (place z))
        (earlierPrimes (previous place r q) C.left C.right)) :=
  (C.otherCut r q S aux z h).support_eq

end PairSchedule
end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.previousCut
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.activeCut
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.baselineCut
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.other_support
