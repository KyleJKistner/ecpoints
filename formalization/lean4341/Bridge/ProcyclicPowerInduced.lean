import Bridge.ProcyclicPowerInduction
import Bridge.ProcyclicPowerModel

/-!
# Primitive geometric models for arbitrary continuous characters

For H the image of the character, use the product of one copy of
its fixed field per coset of H. The deck operator translates between
the copies with the appropriate change of relative coordinates.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4700

namespace ECPoints.Global.RelativeVariety.Induced
open OAI.NumberTheory.RankCircuits.XL North Reef
open Selmer.Primitive ECPoints.Curve.Record
open Function Filter Topology
open scoped Fin.CommRing Classical

variable {N : ℕ} [NeZero N] (α : Additive North.GQ →+ Fin N)
local notation "H₀" => α.range
local notation "I₀" => Fin N ⧸ α.range
local notation "u₀" => QuotientAddGroup.mk' α.range

local notation "L₀" => cut (orbit α)
variable (lc : LC₁ (𝓝) (fun g => α (.ofMul g)))

include lc in
theorem labels_all : Nonempty (Labels N α) := by
  let := (cut_galois (orbit α) (orbit_lc α lc)).2
  let := (cut_galois (orbit α) (orbit_lc α lc)).1
  have het : Algebra.Etale ℚ (L₀) := .mk (Algebra.FormallyEtale.of_isSeparable _ _)
    (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
  obtain ⟨e,he⟩ := orbit_gal α lc
  let u (x : H₀) := e (.ofAdd x)
  let coord (i : Fin N) := (u (pos (H₀) i)).toAlgHom.comp
    (Pi.evalAlgHom ℚ (fun _ : I₀ => (L₀)) ((u₀) i))
  let F : ((I₀) → (L₀)) →ₐ[ℚ] ((I₀) → (L₀)) :=
    AlgHom.pi fun j => (u (carry (H₀) j 1)).toAlgHom.comp
      (Pi.evalAlgHom ℚ (fun _ : I₀ => (L₀)) (j + (u₀) 1))
  refine ⟨{ L := ((I₀) → (L₀))
            rank := induced_degree α lc
            δ := F
            sheet := fun i => (L₀).val.toRingHom.comp (coord i).toRingHom
            injective := ?_
            step := ?_
            action := ?_ }⟩

  · intro i j h
    have eq (v : (I₀) → (L₀)) :
        u (pos (H₀) i) (v ((u₀) i)) = u (pos (H₀) j) (v ((u₀) j)) :=
      Subtype.ext (DFunLike.congr_fun h v)
    have cosets : (u₀) i = (u₀) j := by
      by_contra hn
      have hv := eq (Pi.single ((u₀) i) 1)
      rw [Pi.single_eq_same,Pi.single_eq_of_ne (Ne.symm hn),map_one,map_zero] at hv
      exact one_ne_zero hv
    have eu : u (pos (H₀) i) = u (pos (H₀) j) :=
      AlgEquiv.ext fun x => eq (fun _ => x)
    exact pos_injective (H₀) cosets (congrArg Multiplicative.toAdd (e.injective eu))
  · intro i x
    refine congrArg (L₀).val ?_
    change u (pos (H₀) i) (u (carry (H₀) ((u₀) i) 1) (x ((u₀) i + (u₀) 1))) =
      u (pos (H₀) (i+1)) (x ((u₀) (i+1)))
    rw [pos_step,map_add,show u (pos (H₀) i + carry (H₀) ((u₀) i) 1) = _ from
      map_mul e (.ofAdd (pos (H₀) i)) (.ofAdd (carry (H₀) ((u₀) i) 1))]
    rfl
  · intro g i x
    let b := α.rangeRestrict (.ofMul g)
    have h1 (z : L₀) : g z = (u b z : (L₀)) := by
      change g z = (e (orbit α g) z : (L₀))
      rw [he]
      exact (AlgEquiv.restrictNormalHom_apply (L₀) g z).symm

    change g (u (pos (H₀) i) (x ((u₀) i))) =
      (u (pos (H₀) (i+b.val)) (x ((u₀) (i+b.val))) : (L₀))
    rw [h1,pos_add,mk_add,show u (b + pos (H₀) i) = _ from
      map_mul e (.ofAdd b) (.ofAdd (pos (H₀) i))]
    rfl

end ECPoints.Global.RelativeVariety.Induced

namespace ECPoints.Global.RelativeVariety
open OAI.NumberTheory.RankCircuits.XL North Reef
open _root_.Selmer.Primitive
open ECPoints.RelativeTwist
open scoped Fin.CommRing Topology Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (a : ℕ)
  (α : Additive North.GQ →+ Fin (p.val ^ (a+1)))
local notation "N₀" => p.val ^ (a+1)
local notation "B₀" => RelativeTwist.kernel (pow_succ p.val a)

def modelAll (lc : LC₁ (𝓝) (fun g => α (.ofMul g))) : Model E p a α :=
  ofLabels E p a α (Classical.choice (Induced.labels_all α lc))

end ECPoints.Global.RelativeVariety

#print axioms ECPoints.Global.RelativeVariety.Induced.labels_all
#print axioms ECPoints.Global.RelativeVariety.modelAll
