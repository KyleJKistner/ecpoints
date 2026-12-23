import MRField.PadMatch
import MRField.Arch

/-!
# The same decomposition elements on the two absolute Galois groups
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MRField.Ambient
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.RankCircuits
open scoped Classical
open Local
open OAI.NumberTheory.ShaFiniteness
variable {r : Nat.Primes} (e : Pad r) (ι : qbar →+* Qpbar r.val)
variable (k : Type) [Field k] [NumberField k]

def baseAlgebra : Algebra k ℂ :=
  (qbar.val.comp (Arch.hom k)).toRingHom.toAlgebra

attribute [local instance] baseAlgebra

def embedding : AlgebraicClosure k →ₐ[k] ℂ where
  __ := (qbar.val.comp (Arch.iso k).toAlgHom).toRingHom
  commutes' _ := rfl

abbrev over (g : localGal (Arch.number k) ι) : SAV.GK k :=
  (Arch.group k).symm (resK (Arch.number k) ι g)

theorem match_ground (h : Matches e ι) (g : localGal (Arch.number k) ι) :
    Fixes (move e g.val) (SAV.Descent.ground (embedding k)) := by
  rintro _ ⟨x,rfl⟩
  change move e g.val (Arch.hom k x).val = (Arch.hom k x).val
  rw [moved e ι h, (Arch.base_iff k _).mp ((mem_localGal _ _).mp g.prop) x]

def realized (h : Matches e ι) (g : localGal (Arch.number k) ι) :
    decomposition (SAV.Descent.ground (embedding k)) e :=
  ⟨move e g.val,fixes_sup.mpr ⟨match_ground e ι k h g,move_fixes e g.val⟩⟩

theorem restrict_match (h : Matches e ι) (g : localGal (Arch.number k) ι) :
    restriction (embedding k) e (realized e ι k h g) = over ι k g := by
  apply AlgEquiv.ext
  intro x
  apply (embedding k).injective
  refine (SAV.Descent.cut_apply (embedding k) (overBase e _ (realized e ι k h g)) x).trans ?_
  change move e g.val (Arch.iso k x).val =
    (Arch.iso k ((Arch.iso k).symm (resQ ι g.val (Arch.iso k x)))).val
  rw [AlgEquiv.apply_symm_apply,moved e ι h]

def region := (decompAt (Arch.number k) ι).map (Arch.group k).symm.toMonoidHom
def inertiaRegion := (inertiaAt (Arch.number k) ι).map (Arch.group k).symm.toMonoidHom

theorem contained : inertiaRegion ι k ≤ region ι k :=
  Subgroup.map_mono (inertiaAt_le_decompAt _ _)

theorem region_le (h : Matches e ι) : region ι k ≤ atPlace (embedding k) e := by
  rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
  exact ⟨_,restrict_match e ι k h g⟩

theorem inertia_le_at (h : Matches e ι) :
    inertiaRegion ι k ≤ atInertia (embedding k) e := by
  rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
  exact ⟨realized e ι k h g,move_inertia e g.val hg,restrict_match e ι k h g⟩

end MRField.Ambient
#print axioms MRField.Ambient.region_le
#print axioms MRField.Ambient.inertia_le_at
