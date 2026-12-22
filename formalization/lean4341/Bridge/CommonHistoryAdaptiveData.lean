import Bridge.CommonHistoryAllSlots
import Bridge.CommonHistoryPrepared
import Bridge.HaarFiniteJetPositions

/-!
# A fixed baseline, ordered right marks, and strict observations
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


/-- The right marks are a common ordered family for all targets. -/
structure Stream (G Ω J : Type) (m l r : ℕ) where
  mark : Ω → TrialSlots m l r → Nat.Primes × G
  seen : ℕ → Ω → J
  exceptional : ℕ → Ω → Prop
  enter : Ω → Prop

/-- Baseline information does not depend on the right marks. -/
structure Data {G : Type} [CommGroup G] [Fintype G] {p : Nat.Primes} {k : ℕ}
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : ProfileChar p k)
    (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))) (m l r : ℕ) where
  B : Finset Nat.Primes
  left : TrialSlots m l r → Nat.Primes
  α : TrialSlots m l r → ProfileChar p k
  z : TrialSlots m l r → B → Multiplicative (ZMod (p.val ^ (k+1)))
  L : TrialSlots m l r → BaselineLabel E χ
  exclude : Finset Nat.Primes → Finset Nat.Primes

variable {G Ω J : Type} [CommGroup G] [Fintype G] {p : Nat.Primes}
    {k d m l r : ℕ} {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k}
    {ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))}
    (D : Data E χ ℓ m l r) (H : Stream G Ω J m l r) (hr : 0 < r)
    (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
    (odd : 2 < p.val) (w : Target d m)


structure Data.Valid : Prop where
  distinct : Function.Injective D.left
  label : ∀ t, D.left t ≠ (D.L t).q
  inside : ∀ R t, D.left t ∈ D.exclude R
  before : ∀ R, R ⊆ D.exclude R
  ramified : ∀ R v, IsRamifiedAt v χ → v ∈ D.exclude R

omit [CommGroup G] [Fintype G] in
def Stream.right (x : Ω) (t : TrialSlots m l r) : Nat.Primes := (H.mark x t).1

omit [CommGroup G] [Fintype G] in
def Stream.prefix (x : Ω) (n : ℕ) : Finset Nat.Primes :=
  (Finset.univ.filter fun t : TrialSlots m l r => t.val < n).image (H.right x)

omit [CommGroup G] [Fintype G] in
def Stream.Agree (n : ℕ) (x y : Ω) : Prop :=
  ∀ t : TrialSlots m l r, t.val < n → H.mark x t = H.mark y t

omit [CommGroup G] [Fintype G] in
theorem Stream.mem_prefix (x : Ω) (n : ℕ) (v : Nat.Primes) :
    v ∈ H.prefix x n ↔ ∃ t : TrialSlots m l r, t.val < n ∧ H.right x t = v := by
  simp only [Stream.prefix,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]

omit [CommGroup G] [Fintype G] in
theorem Stream.same {x y : Ω} {n : ℕ} (h : H.Agree n x y) :
    H.prefix x n = H.prefix y n := by
  apply Finset.image_congr
  intro t ht
  exact congrArg Prod.fst (h t (Finset.mem_filter.mp ht).2)

omit [CommGroup G] [Fintype G] in
structure Stream.Known : Prop where
  record : ∀ t : TrialSlots m l r, ∀ x y, H.seen t.val x = H.seen t.val y → H.Agree t.val x y
  flags : ∀ t : TrialSlots m l r, ∀ x y, H.seen t.val x = H.seen t.val y →
    (H.enter x ↔ H.enter y) ∧
      ∀ n ≤ t.val, (H.exceptional n x ↔ H.exceptional n y)

/-- Total version of the right character. Admissibility is automatic
on every hit, even if it was not supplied on the ambient sample. -/
def projection (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))) (a : Nat.Primes × G) :
    ProfileChar p k :=
  if h : orderOf a.2 ∣ a.1.val - 1 then
    ℓ.comp (Orientation.conductor.factor a.1 a.2 h) else 1

omit [Fintype G] in
theorem projection_eq (a : Nat.Primes × G) (h : orderOf a.2 ∣ a.1.val - 1) :
    projection ℓ a = ℓ.comp (Orientation.conductor.factor a.1 a.2 h) := by
  simp only [projection,h,↓reduceDIte]

def Data.delta (x : Ω) (t : TrialSlots m l r) : ProfileChar p k :=
  projection ℓ (H.mark x t) / D.α t

abbrev Block (w : Target d m) (l : ℕ) := Fin w.order × Fin l

def spot (w : Target d m) (q : Block w l) (a : Fin r) : TrialSlots m l r :=
  trialPositions w.below l r (finProdFinEquiv q,a)

theorem spot_val (q : Block w l) (a : Fin r) :
    (spot w q a).val = a.val + r * trialOrder q := rfl

theorem spot_before {q z : Block w l} (h : trialOrder z < trialOrder q) (i a : Fin r) :
    (spot w z i).val < (spot w q a).val := by
  rw [spot_val,spot_val]
  have step := Nat.mul_le_mul_left r h
  change r * (trialOrder z + 1) ≤ r * trialOrder q at step
  rw [Nat.mul_add,Nat.mul_one] at step
  omega

#print axioms Stream.same
#print axioms spot_before

end Adaptive
end PairSchedule
end ECPoints.Conductor.HaarFinite
