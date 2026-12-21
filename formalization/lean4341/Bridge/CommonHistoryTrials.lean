import Bridge.CommonHistoryInduction

/-!
# Explicit prime-pair tests implying every mixed coefficient
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL Reef North
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Curve
open Selmer Selmer.Primitive Selmer.SwitchRing ReadRing DualNumber TrivSqZeroExt ResidualRows Matrix
open scoped Classical Fin.CommRing ECPoints.Tate

variable {p : Nat.Primes} {k j l d : ℕ} {Γ I : Type} [Group Γ]
    (place : Fin j × Fin l ↪ I) (q : Fin j × Fin l) (V : ResidualMatrix p d)
    (ψ : I → Additive Γ →+ Fin (p.val ^ (k + 1))) (r : Fin j × Fin l → ℕ)

open ECPoints.Global.Prime.Excision
open Selmer.SwitchRing.Frame (Two)

namespace PairSchedule

variable [Fintype I] [DecidableEq I] {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}
    {place} (C : PairSchedule E δ place) (S : SwitchSource E χ δ)
    (aux : S.Auxiliary)
    (K : Coef.Model p.val (p.val ^ (k + 1)))

attribute [local instance] arrayStar
open ECPoints.Statement
open ECPoints.Global.RelativeVariety Residues ECPoints.PrimePowerSwitch
open Selmer.SwitchRing.Frame.Arithmetic

variable (odd : 2 < p.val)
   (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
   {m : ℕ} (hm : 0 < m)
   {Δ : Matrix (Fin d) (Fin d) (Frame.B K.C m I)}
   (Y : S.Framed K odd hm b Δ)
   (minimal : Δ.map (Frame.ρ K.C hm I) = 0) (hr : Function.Injective r)


variable (L : Fin j × Fin l → BaselineLabel E χ)

/-- The only old places outside the nonquiet baseline. -/
def remembered : Finset Nat.Primes :=
  insert (L q).q (earlierPrimes (previous place r q) C.left C.right)

/-- Intrinsic arithmetic trial, with the label and order exposed. -/
structure Trial : Prop where
  distinct : ∀ a, C.left (place a) ≠ (L a).q
  fresh : ∀ a, ¬IsRamifiedAt (C.right (place a)) χ
  win : ∀ a, Wins E χ a r (C.remembered a r L) (δ ∘ previous place r a) b odd V
    (δ (place a)) (C.left (place a)) (C.right (place a))

include aux Y minimal hr in
theorem trial_iff
    (hd : ∀ a, C.left (place a) ≠ (L a).q)
    (hf : ∀ a, ¬IsRamifiedAt (C.right (place a)) χ) :
    JetPattern (K.C.residue hm) Δ place r V ↔ C.Trial V r odd b L := by
  let cuts := fun a => (C.step r a S aux).baselineCut (L a) (hd a) (hf a)
  exact (C.pattern_iff V r S aux cuts K odd b hm Y minimal hr).trans
    ⟨fun h => ⟨hd,hf,h⟩, fun h => h.win⟩

include aux Y minimal hr in
theorem trial_admits
    (hd : ∀ a, C.left (place a) ≠ (L a).q)
    (hf : ∀ a, ¬IsRamifiedAt (C.right (place a)) χ)
    (past : ∀ a ∈ earlier r q, Wins E χ a r (C.remembered a r L)
      (δ ∘ previous place r a) b odd V (δ (place a)) (C.left (place a)) (C.right (place a))) :
    Nonempty (PairSchedule.Prior E χ q r (C.remembered q r L)
      (δ ∘ previous place r q) b odd) := by
  let cuts := fun a => (C.step r a S aux).baselineCut (L a) (hd a) (hf a)
  exact C.admits q V r S aux cuts K odd b hm Y minimal hr past

end PairSchedule

open ECPoints.Global.RelativeVariety Residues

/-- One selected array per desired shape. No simultaneous presentation,
cochain, annihilator or basis-lift hypothesis is part of this input. -/
def PrimeTrials {E : WeierstrassCurve ℚ} [E.IsElliptic] {χ : ProfileChar p k}
    (δ : I → ProfileChar p k) (odd : 2 < p.val)
    (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
    (m l : ℕ) : Prop :=
  ∀ w : Target d m, ∃ (u : Fin w.order × Fin l ↪ I) (r : Fin w.order × Fin l → ℕ)
      (C : PairSchedule E δ u) (L : Fin w.order × Fin l → BaselineLabel E χ),
      Function.Injective r ∧ C.Trial (w.matrix p) r odd b L

theorem PrimeTrials.jets [Fintype I] [DecidableEq I] {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k} {odd : 2 < p.val}
    {b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ))}
    {m n : ℕ} (h : PrimeTrials δ odd b m l)
    (S : SwitchSource E χ δ) (aux : S.Auxiliary) (K : Coef.Model p.val (p.val ^ (k+1)))
    (hn : 0 < n) {Δ : Matrix (Fin d) (Fin d) (Frame.B K.C n I)}
    (Y : S.Framed K odd hn b Δ) (minimal : Δ.map (Frame.ρ K.C hn I) = 0) :
    JetTargets m l (K.C.residue hn) Δ := by
  intro w
  obtain ⟨u,r,C,L,hr,t⟩ := h w
  exact ⟨u,r,hr,(C.trial_iff (w.matrix p) r S aux K odd b hn Y minimal hr L t.distinct
    t.fresh).mpr t⟩

end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.trial_iff
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.trial_admits
#print axioms ECPoints.Conductor.HaarFinite.PrimeTrials.jets
