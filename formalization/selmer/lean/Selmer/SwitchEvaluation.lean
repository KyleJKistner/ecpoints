import Selmer.SwitchRingLocal
import Selmer.TwistFamily

/-!
# Evaluating the actual group algebra action on cochains

The baseline representation is a matrix representation. The switch map
ν absorbs the inverse in the twist convention. The action at a group
element γ on the source is the baseline action times [ν(γ)]. Character
evaluation gives the action times χ(ν(γ)) on the specialized module.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing
open Matrix Normalize Boundary ContinuousFibre

variable {R G Γ I : Type*} [CommRing R] [CommGroup G] [Fintype G] [DecidableEq G]
  [Group Γ] [Fintype I] [DecidableEq I]

def twist (a : Γ →* Matrix I I R) (d : Γ →* R) :
    Γ →* Module.End R (I → R) where
  toFun g := d g • differential (a g)
  map_one' := by
    apply LinearMap.ext
    intro x
    change d 1 • ((a 1) *ᵥ x) = x
    rw [map_one,map_one,one_smul,Matrix.one_mulVec]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change d (g*h) • (a (g*h) *ᵥ x) = d g • (a g *ᵥ (d h • (a h *ᵥ x)))
    rw [map_mul,map_mul,Matrix.mulVec_smul,Matrix.mulVec_mulVec,MulAction.mul_smul]

variable (a : Γ →* Matrix I I R) (ν : Γ →* G) (χ : G →* R)

def universal : Γ →* Module.End (GroupRing R G) (I → GroupRing R G) :=
  twist ((scalar G).mapMatrix.toMonoidHom.comp a) ((gen R).comp ν)

def specialized : Γ →* Module.End R (I → R) := twist a (χ.comp ν)

abbrev vector (χ : G →* R) := (mapVector (ι := I) (eval χ)).toAddMonoidHom

theorem action (g : Γ) (x : I → GroupRing R G) :
    vector χ (universal a ν g x) = specialized a ν χ g (vector χ x) := by
  change (eval χ) ∘ (gen R (ν g) • ((a g).map (scalar G) *ᵥ x)) =
    χ (ν g) • (a g *ᵥ ((eval χ) ∘ x))
  have h : ((a g).map (scalar G)).map (eval χ) = a g :=
    Matrix.ext fun i j => eval_scalar χ _
  have e := RingHom.map_mulVec (eval χ) ((a g).map (scalar G)) x
  rw [h] at e
  funext i
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, eval_gen, e]

variable {S : Type*} {A : Sites Γ S} {N : Γ → Filter Γ}
  {O : ∀ v, A.D v → Filter (A.D v)}
  (F : Diagram A (universal a ν) N O)
  (H : Diagram A (specialized a ν χ) N O)

theorem quotient (pos : ∀ v, FibreQuotient.PositiveTerms (F.pos v) (H.pos v)
    (RingHom.ker (eval χ)) (vector χ)) :
    FibreQuotient.Data F H (eval χ) (vector χ) where
  ring_surjective := eval_surjective χ
  surjective := (QuotientKernel.vector (eval_surjective χ)).surj
  smul := (QuotientKernel.vector (eval_surjective χ)).smul
  act := action a ν χ
  kernel x := ((QuotientKernel.vector (eval_surjective χ)).kernel x).mp
  pos := pos

/-- Arithmetic data at a particular evaluated action. The action, quotient
on coefficient vectors and group ring evaluation have already been fixed.
Only the positive summands require local comparison. -/
structure AtCharacter [StarRing R] (J Y : Type*) [CommRing J] [StarRing J]
    [AddCommGroup Y] [Module J Y] (π : J) (m : ℕ) (fJ : J →+* R) where
  fibre : Diagram A (specialized a ν χ) N O
  pos : ∀ v, FibreQuotient.PositiveTerms (F.pos v) (fibre.pos v)
    (RingHom.ker (eval χ)) (vector χ)
  comparison : FibreSubgroup.Local fibre
  action : Γ →* Module.End J Y
  seq : GlobalTorsion.Sequence fJ (π ^ m) (specialized a ν χ) action
  orbits : GlobalTorsion.Orbits action N
  fixed : ∀ x, (∀ g, action g x = x) → x = 0
  places : ∀ v, Submodule J (FibreSubgroup.H1 (action.comp (A.loc v)) (O v))
  preimage : seq.Preimage fibre places

variable [StarRing R] {J Y : Type*} [CommRing J] [StarRing J]
    [AddCommGroup Y] [Module J Y] {π : J} {m : ℕ} {fJ : J →+* R}

def asTwist (hstar : ∀ z, eval χ (star z) = star (eval χ z))
    (D : AtCharacter a ν χ F J Y π m fJ) :
    Twist F R (I → R) J Y π m fJ where
  eval := eval χ
  respects := hstar
  finiteAction := specialized a ν χ
  finiteFibre := D.fibre
  coeff := vector χ
  change := quotient a ν χ F D.fibre D.pos
  comparison := D.comparison
  action := D.action
  seq := D.seq
  orbits := D.orbits
  fixed := D.fixed
  places := D.places
  preimage := D.preimage

end Selmer.SwitchRing

#print axioms Selmer.SwitchRing.action
#print axioms Selmer.SwitchRing.quotient
#print axioms Selmer.SwitchRing.asTwist
