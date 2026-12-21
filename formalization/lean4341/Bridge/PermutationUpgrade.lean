module

public import OAI.NumberTheory.Transcendence.Modularity.Def.SieveInterpolate
public import OAI.NumberTheory.Transcendence.Modularity.Def.LocalShapiro
public import Mathlib.GroupTheory.Sylow
import all OAI.NumberTheory.Transcendence.Modularity.Def.SieveUpgrade

/-!
# Two permutation modules suffice for the additivity test

A variant of the criterion of OAI's SieveUpgrade, using its
coinduction and reduced-power lemmas. A free permutation cover of
each representation only requires the regular module and the
permutation module of one Sylow subgroup.

Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI.NumberTheory.Transcendence.Modularity.Def.SieveUpgrade.
Apache License 2.0. The hypotheses and free cover are changed here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ECPoints.Global.Permutation
open OAI.NumberTheory.Transcendence.Modularity.Def
open LocalEP SESUpgrade
open Function Representation

attribute [local instance] factInterp

variable {p : Nat.Primes} {G : Type} [Group G] [Finite G]
local notation "k" => ZMod p
variable {d : ValuationOnReps p G}
variable {M : Type} [AddCommGroup M] [Module (ZMod p) M] [Finite M]

theorem coset_zero (P : Subgroup G) (hp : IsPGroup p P)
    (hd : IsValuationOnReps p G d) (hs : SESLaw p G d (· ≤ ·))
    (hreg : d (perm k G (G ⧸ (⊥ : Subgroup G))) = 0)
    (hP : d (perm k G (G ⧸ P)) = 0) (μ : Representation k G M) :
    d (permute μ (G ⧸ P)) = 0 := by
  rw [hd.iso (asCoind μ P)]
  refine le_antisymm (coind_le hp hd hs hP _) ?_
  classical
  let := Fintype.ofFinite (G × M)
  let := MulAction.compHom M μ
  let Y := G × M
  let v (y : Y) := y.2
  have hv (g : G) (y : Y) : v (g • y) = μ g (v y) := rfl
  let π := perm.lift μ v hv
  let f : IntertwiningMap (rest (perm k G Y) P) (rest μ P) :=
    ⟨π.toLinearMap, fun s => π.isIntertwining' s.val⟩
  have hf : Surjective f := fun m =>
    ⟨_,perm.lift_single μ v hv (1,m)⟩
  have e := coind_subadd hs f hf
  let X := (G ⧸ P) × Y
  let E : (perm k G X).Equiv (permute (perm k G Y) (G ⧸ P)) :=
    .mk (.curry ..) fun _ => rfl
  have h (x : X) : MulAction.stabilizer G x = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    have eq : g*x.2.1 = x.2.1 := congrArg (fun y : X => y.2.1) hg
    exact mul_right_cancel (eq.trans (one_mul _).symm)
  have hz : d (perm k G X) = 0 := hd.perm_zero _ fun x => by rw [h]; exact hreg
  rw [← hd.iso (E.trans (asCoind _ P)),hz] at e
  exact e.trans (add_le_of_nonpos_left (coind_le hp hd hs hP _))

theorem additive (P : Sylow p G) (hd : IsValuationOnReps p G d)
    (hs : SESLaw p G d (· ≤ ·))
    (hreg : d (perm k G (G ⧸ (⊥ : Subgroup G))) = 0)
    (hP : d (perm k G (G ⧸ (P : Subgroup G))) = 0) :
    SESLaw p G d (· = ·) := by
  let X := G ⧸ (P : Subgroup G)
  let := Fintype.ofFinite X
  have hc : (Fintype.card X : k) ≠ 0 := by
    rw [Ne,Fintype.card_eq_nat_card,ZMod.natCast_eq_zero_iff]
    exact P.not_dvd_index
  have hneg {V : Type} [AddCommGroup V] [Module k V] [Finite V] (ρ : Representation k G V) :
      d (red X ρ) = -d ρ := by
    rw [eq_neg_iff_add_eq_zero,← hd.prod,hd.iso (redSplit X hc ρ)]
    exact coset_zero _ P.isPGroup' hd hs hreg hP ρ
  intro L M N _ _ _ _ _ _ _ _ _ ℓ μ ν i π hi e hp
  refine le_antisymm (hs i π hi e hp) ?_
  have h := red_le X hs i π hi e hp
  rw [hneg,hneg,hneg,← neg_add,neg_le_neg_iff] at h
  exact h

end ECPoints.Global.Permutation

#print axioms ECPoints.Global.Permutation.coset_zero
#print axioms ECPoints.Global.Permutation.additive
