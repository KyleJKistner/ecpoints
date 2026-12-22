import Bridge.CommonHistoryAdaptiveData

/-!
# Selecting the first hit using only earlier winning blocks
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Reef North
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Curve
open Selmer Selmer.Primitive Selmer.SwitchRing ReadRing DualNumber TrivSqZeroExt ResidualRows Matrix
open scoped Classical Fin.CommRing ECPoints.Tate


open ECPoints.Global.Prime.Excision
open Selmer.SwitchRing.Frame (Two)
open ECPoints.Global.RelativeVariety Residues ECPoints.PrimePowerSwitch
open Selmer.SwitchRing.Frame.Arithmetic
open CommonHistory
open scoped Topology

namespace PairSchedule

namespace Adaptive
open ECPoints.Statement ECPoints.PowerLocal ECPoints.PowerLocal.Replacement
open ECPoints.Global.Prime.Excision
open scoped Classical


variable {G Ω J : Type} [CommGroup G] [Fintype G] {p : Nat.Primes}
    {k d m l r : ℕ} {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k}
    {ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))}
    (D : Data E χ ℓ m l r) (H : Stream G Ω J m l r) (hr : 0 < r)
    (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
    (odd : 2 < p.val) (w : Target d m)


abbrev Picks (w : Target d m) (q : Block w l) (r : ℕ) := ↥(earlier trialOrder q) → Fin r

def priorPlaces (w : Target d m) (q : Block w l) (f : Picks w q r) :
    ↥(earlier trialOrder q) → TrialSlots m l r :=
  fun i => spot w i.val (f i)

def Data.remembers (x : Ω) (q : Block w l) (f : Picks w q r) (a : Fin r) : Finset Nat.Primes :=
  insert (D.L (spot w q a)).q (earlierPrimes (priorPlaces w q f) D.left (H.right x))

def Data.chars (x : Ω) (q : Block w l) (f : Picks w q r) :
    ↥(earlier trialOrder q) → ProfileChar p k :=
  D.delta H x ∘ priorPlaces w q f

def Data.fires (x : Ω) (q : Block w l) (f : Picks w q r) (a : Fin r) : Prop :=
  let t := spot w q a
  H.right x t ∉ D.exclude (H.prefix x t.val) ∧
    serves E χ q trialOrder (D.remembers H w x q f a) (D.chars H w x q f) b odd ℓ
      D.B (D.z t) (D.left t) (D.α t) (w.matrix p) (H.mark x t)

def firstHit (hr : 0 < r) (P : Fin r → Prop) : Fin r :=
  let s := Finset.univ.filter P
  if h : s.Nonempty then s.min' h else ⟨0,hr⟩

theorem firstHit_of_chosen {P : Fin r → Prop} (a : Fin r) (hit : P a)
    (none : ∀ i, i < a → ¬P i) : firstHit hr P = a := by
  let s := Finset.univ.filter P
  have ha : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩
  have h : s.Nonempty := ⟨_,ha⟩
  have eq : firstHit hr P = s.min' h := by
    change (if e : s.Nonempty then s.min' e else (⟨0,hr⟩ : Fin r)) = s.min' h
    split
    · rfl
    · contradiction
  rw [eq]
  exact le_antisymm (s.min'_le _ ha)
    (le_of_not_gt fun ne => none _ ne (Finset.mem_filter.mp (s.min'_mem h)).2)

def Data.pick (x : Ω) : Block w l → Fin r :=
  (measure (trialOrder : Block w l → ℕ)).wf.fix
    (C := fun _ => Fin r) fun q prev =>
      firstHit hr (D.fires H b odd w x q
        (fun i => prev i.val (Finset.mem_filter.mp i.property).2))

def Data.earlierPicks (x : Ω) (q : Block w l) : Picks w q r :=
  fun i => D.pick H hr b odd w x i.val

def Data.hits (x : Ω) (q : Block w l) : Fin r → Prop :=
  D.fires H b odd w x q (D.earlierPicks H hr b odd w x q)

def Data.past (x : Ω) (q : Block w l) : Fin r → Finset Nat.Primes :=
  D.remembers H w x q (D.earlierPicks H hr b odd w x q)

def Data.signs (x : Ω) (q : Block w l) : ↥(earlier trialOrder q) → ProfileChar p k :=
  D.chars H w x q (D.earlierPicks H hr b odd w x q)

theorem Data.pick_eq (x : Ω) (q : Block w l) :
    D.pick H hr b odd w x q = firstHit hr (D.hits H hr b odd w x q) := by
  rw [Data.pick,WellFounded.fix_eq]
  rfl

theorem Data.hits_iff (x : Ω) (q : Block w l) (a : Fin r) :
    let t := spot w q a
    D.hits H hr b odd w x q a ↔ H.right x t ∉ D.exclude (H.prefix x t.val) ∧
      serves E χ q trialOrder (D.past H hr b odd w x q a)
        (D.signs H hr b odd w x q) b odd ℓ
        D.B (D.z t) (D.left t) (D.α t) (w.matrix p) (H.mark x t) := Iff.rfl

#print axioms Data.pick_eq
#print axioms Data.hits_iff

end Adaptive
end PairSchedule
end ECPoints.Conductor.HaarFinite
