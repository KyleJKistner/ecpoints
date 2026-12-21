import Bridge.KummerClasses
import Bridge.LocalLattice
import Bridge.EquivariantIndex

/-!
# Equivariant maps from local units through the Kummer quotient
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace ECPoints.Local.Classes
open OAI.NumberTheory.Transcendence Arith LocalCoh Arith.Local
open Function IntermediateField Representation Module
open ECPoints.Lattice

variable {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p

section Factor
variable {U D W H : Type} [AddCommGroup U] [AddCommGroup D] [AddCommGroup W] [Group H]
  [Module (ZMod p) D] [Module (ZMod p) W] (q : U →+ D)
  (sur : Surjective q) (ker : ∀ u, q u = 0 ↔ ∃ y : U, p • y = u)

include sur ker in
theorem factors (f : U →+ W) : ∃ g : D →ₗ[k] W, ∀ x, g (q x) = f x := by
  have h : q.ker ≤ f.ker := by
    intro x hx
    obtain ⟨y,rfl⟩ := (ker x).mp hx
    rw [AddMonoidHom.mem_ker,map_nsmul,← Nat.cast_smul_eq_nsmul k,ZMod.natCast_self,zero_smul]
  let F : D →+ W := q.liftOfSurjective sur ⟨f,h⟩
  refine ⟨F.toZModLinearMap p,fun x => ?_⟩
  change F (q x) = f x
  simp [F]

include sur ker in
theorem finite_maps [Finite D] [Finite W] : Finite (U →+ W) := by
  have : Finite (D →ₗ[k] W) :=
    Finite.of_injective (fun l : D →ₗ[k] W => (l : D → W)) DFunLike.coe_injective
  refine Finite.of_surjective (fun l : D →ₗ[k] W => l.toAddMonoidHom.comp q) ?_
  intro f
  obtain ⟨g,hg⟩ := factors q sur ker f
  exact ⟨g,AddMonoidHom.ext hg⟩

variable (α : Action H U) (ν : Representation (ZMod p) H D)
    (ρ : Representation (ZMod p) H W) (act : ∀ h x, q ((α h).toAdd x) = ν h (q x))

def descend : IntertwiningMap ν ρ → EH α ρ :=
  fun f => ⟨f.toLinearMap.toAddMonoidHom.comp q,fun h x => by
    change f (q ((α h).toAdd x)) = ρ h (f (q x))
    rw [act,f.isIntertwining]⟩

include sur ker in
theorem descend_bij : Bijective (descend q α ν ρ act) := by
  constructor
  · intro f g h
    refine IntertwiningMap.ext (LinearMap.ext fun x => ?_)
    obtain ⟨a,rfl⟩ := sur x
    exact DFunLike.congr_fun (congrArg Subtype.val h) a
  · intro f
    obtain ⟨g,hg⟩ := factors q sur ker f.val
    have e (h : H) : g.comp (ν h) = (ρ h).comp g := by
      refine LinearMap.ext fun x => ?_
      obtain ⟨a,rfl⟩ := sur x
      rw [LinearMap.comp_apply,LinearMap.comp_apply,← act,hg,hg]
      exact f.property h a
    exact ⟨⟨g,e⟩,Subtype.ext (AddMonoidHom.ext hg)⟩

end Factor

variable (N : Subgroup (GQp p)) [N.Normal] (op : IsOpen (N : Set (GQp p)))
  (tr : N ≤ (tate p).ker)
local notation "G" => GQp p
local notation "A" => Additive (fixedField N)ˣ
local notation "X" => Z (trivR k N)
local notation "U" => Lattice.unitHom N op

theorem unit_mk (g : G) (x : A) :
    inc N (((Lattice.unitHom N op) (QuotientGroup.mk' N g)).toAdd x).toMul =
    (whole p).act g (inc N x.toMul) :=
  Units.ext (Lattice.unitAction_mk N op g x)

theorem unit_act (h : G ⧸ N) (x : A) :
    mapTo N op tr ((U h).toAdd x) =
      QuotientGroup.lift N _ (Euler.twisted_trivial N (tate p) tr) h (mapTo N op tr x) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N h
  exact equivariant N op tr g _ _ (unit_mk N op g x)

variable {W : Type} [AddCommGroup W] [Module (ZMod p) W] (ρ : Representation (ZMod p) (GQp p ⧸ N) W)

omit [N.Normal] in
include op tr in
theorem finite_unit_maps [Finite W] : Finite (A →+ W) := by
  have := finite_X N op tr
  exact finite_maps (mapTo N op tr) (onto N op tr) (kernel N op tr)

theorem unit_count :
    Nat.card (IntertwiningMap (QuotientGroup.lift N _ (Euler.twisted_trivial N (tate p) tr)) ρ) =
    Nat.card (EH (Lattice.unitHom N op) ρ) :=
  Nat.card_congr (Equiv.ofBijective _ (descend_bij (mapTo N op tr)
    (onto N op tr) (kernel N op tr) U _ ρ (unit_act N op tr)))

end ECPoints.Local.Classes
#print axioms ECPoints.Local.Classes.unit_count
