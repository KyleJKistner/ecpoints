import Bridge.CommonHistoryTrial

/-!
# Prefix induction and the arithmetic jet pattern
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
    (aux : S.Auxiliary) (cuts : ∀ a, (C.step r a S aux).Cut)
    (K : Coef.Model p.val (p.val ^ (k + 1)))

attribute [local instance] arrayStar
open ECPoints.Global.RelativeVariety Residues ECPoints.PrimePowerSwitch
open Selmer.SwitchRing.Frame.Arithmetic

variable (odd : 2 < p.val)
   (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
   {m : ℕ} (hm : 0 < m)
   {Δ : Matrix (Fin d) (Fin d) (Frame.B K.C m I)}
   (Y : S.Framed K odd hm b Δ)
   (minimal : Δ.map (Frame.ρ K.C hm I) = 0) (hr : Function.Injective r)


/-- The test imposed on the position, stated entirely on absolute
characters and the prime pairs. -/
def passed : Prop :=
  Wins E χ q r (cuts q).previous (δ ∘ previous place r q) b odd V
    (δ (place q)) (C.left (place q)) (C.right (place q))

include Y minimal hr in
theorem on_prefix
    (won : ∀ z ∈ earlier r q, C.passed z V r S aux cuts odd b) :
    ∀ z ∈ earlier r q, (oldArrayTest place z V S.changeBy r).Holds (K.C.residue hm) Δ := by
  intro z
  induction z using (measure r).wf.induction with
  | h z ih =>
    intro hz
    refine (C.step_iff z V r S aux (cuts z) K odd b hm Y rfl rfl minimal hr ?_).mpr (won z hz)
    intro w hw
    have lt := (Finset.mem_filter.mp hw).2
    exact ih w lt (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt.trans (Finset.mem_filter.mp hz).2⟩)

include Y minimal hr in
theorem admits
    (won : ∀ z ∈ earlier r q, C.passed z V r S aux cuts odd b) :
    Nonempty (PairSchedule.Prior E χ q r (cuts q).previous (δ ∘ previous place r q) b odd) :=
  C.prior_after q V r S aux (cuts q) K odd b hm Y rfl rfl minimal hr
    (C.on_prefix q V r S aux cuts K odd b hm Y minimal hr won)

include Y minimal hr in
theorem pattern_iff :
    JetPattern (K.C.residue hm) Δ place r V ↔
      ∀ a, C.passed a V r S aux cuts odd b := by
  constructor
  · intro pat
    have full (a : Fin j × Fin l) :
        (oldArrayTest place a V S.changeBy r).Holds (K.C.residue hm) Δ :=
      (arrayTest S.changeBy place r a V).holds_map
        (priorProjection (ZMod p.val) (j-1) (earlier r a))
        (oldArrayTest place a V S.changeBy r) (fun _ => rfl) rfl (pat a)
    intro a
    exact (C.step_iff a V r S aux (cuts a) K odd b hm Y rfl rfl minimal hr
      (fun z _ => full z)).mp (full a)
  · intro win
    apply jetPattern_of_oldArrayTest place V S.changeBy r
    intro a
    exact (C.step_iff a V r S aux (cuts a) K odd b hm Y rfl rfl minimal hr
      (C.on_prefix a V r S aux cuts K odd b hm Y minimal hr (fun z _ => win z))).mpr (win a)

end PairSchedule
end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.on_prefix
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.admits
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.pattern_iff
