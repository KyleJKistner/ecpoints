import MRField.Release.MRGeometry.BaseGrowth
import MRField.Release.MRGeometry.BaseChange
import MRField.Release.ScoutGalois

/-! # Move only the geometric tests to the chosen complex copy of k

Keep the conductor and the original character as they were. On the
complex copy use the character whose value in OAI's Galois coordinates
is precisely the original value under the host's Arch.marks. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6900
namespace MRGeometry.Base
open MRField OAI.NumberTheory.Transcendence Groups MRScout.Fields
open scoped Classical Topology
attribute [local instance] MRScout.Fields.alg
variable (k : Type) [Field k] [NumberField k]
local notation "K" => Arch.number k

def chosen : k →+* K where
  toFun x := ⟨(Arch.hom k x).val,Arch.hom k x,⟨x,rfl⟩,rfl⟩
  map_zero' := by apply Subtype.ext; exact congrArg (fun z : qbar => z.val) (map_zero (Arch.hom k))
  map_one' := by apply Subtype.ext; exact congrArg (fun z : qbar => z.val) (map_one (Arch.hom k))
  map_add' x y := by apply Subtype.ext; exact congrArg (fun z : qbar => z.val) (map_add (Arch.hom k) x y)
  map_mul' x y := by apply Subtype.ext; exact congrArg (fun z : qbar => z.val) (map_mul (Arch.hom k) x y)

theorem chosen_onto : Function.Surjective (chosen k) := by
  rintro ⟨_,y,⟨x,rfl⟩,rfl⟩
  exact ⟨x,rfl⟩

def closures : AlgebraicClosure K ≃+* AlgebraicClosure k :=
  (identification K).toRingEquiv.trans (Arch.iso k).symm.toRingEquiv

theorem scales (x : k) :
    closures k (algebraMap K _ (chosen k x)) = algebraMap k _ x := by
  change (Arch.iso k).symm ((identification K) (algebraMap K _ (chosen k x))) = _
  rw [AlgEquiv.commutes]
  exact (Arch.iso k).symm_apply_apply (algebraMap k _ x)

def group : SAV.GK k ≃ₜ* GK K where
  toMulEquiv := Arch.group k
  continuous_toFun := Arch.continuous_group k
  continuous_invFun := Arch.continuous_back k

def back : SAV.GK K ≃ₜ* SAV.GK k := (absolute K).symm.trans (group k).symm

theorem back_apply (g : GK K) :
    back k (absolute K g) = (Arch.group k).symm g := by
  change (group k).symm ((absolute K).symm (absolute K g)) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  rfl

theorem agrees (g : SAV.GK K) (z : AlgebraicClosure K) :
    back k g (closures k z) = closures k (g z) := by
  obtain ⟨t,rfl⟩ := (absolute K).surjective g
  rw [back_apply]
  change (Arch.iso k).symm (t.val (Arch.iso k ((Arch.iso k).symm (identification K z)))) =
    (Arch.iso k).symm (identification K (MRScout.Fields.transport K t z))
  rw [AlgEquiv.apply_symm_apply,MRScout.Fields.transport_apply]

def read : Character k ≃* Character K := pull (back k)

theorem read_mark (χ : Character k) (g : GK K) :
    read k χ (absolute K g) = Arch.marks k χ g := by
  change χ (back k (absolute K g)) = χ ((Arch.group k).symm g)
  rw [back_apply]

variable {k} (A : SAV.AbVar k)
def view : SAV.AbVar K := extend A (chosen k)

def geometric : Geom (view A) ≃+ Geom A := points A (chosen k) (closures k) (scales k)

theorem equivariant (g : SAV.GK K) (x : Geom (view A)) :
    geometric A ((view A).act g x) = A.act (back k g) (geometric A x) :=
  points_map A (chosen k) (closures k) (scales k)
    (SAV.galHom K g) (SAV.galHom k (back k g)) (agrees k g) x

theorem transfer (χ : Character k) :
    orderOf (read k χ) = orderOf χ ∧
    (Stable A χ.cut ↔ Stable (view A) (read k χ).cut) ∧
    (Growth A χ.cut ↔ Growth (view A) (read k χ).cut) :=
  ⟨pull_order (back k) χ,stable_iff _ _ (equivariant A) χ,
    growth_iff _ _ (equivariant A) χ⟩

end MRGeometry.Base
#print axioms MRGeometry.Base.chosen_onto
#print axioms MRGeometry.Base.read_mark
#print axioms MRGeometry.Base.equivariant
#print axioms MRGeometry.Base.transfer
