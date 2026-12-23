import MRField.FiniteRay
import MRField.Cohomology

/-!
# Restricting residual cocycles to a splitting field
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 660000
namespace MRField.Ray
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Local
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {L : IntermediateField ℚ ℂ} [NumberField L] (ρ : DiscreteAction G M)
    (B : AddSubgroup M) (f : GK L →* G) (S : Finset (FinPlace L))

def pool : AddSubgroup (G → M) where
  carrier := {z | z ∈ ρ.cycles ∧ (∀ g, z g ∈ B) ∧
    ∀ v ∉ S, ∀ t ∈ inertiaGroup v, z (f t) = 0}
  zero_mem' := ⟨ρ.cycles.zero_mem,fun _ => B.zero_mem,fun _ _ _ _ => rfl⟩
  add_mem' {z w} hz hw := ⟨ρ.cycles.add_mem hz.1 hw.1,
    fun g => B.add_mem (hz.2.1 g) (hw.2.1 g),
    fun v hv t ht => by rw [Pi.add_apply,hz.2.2 v hv t ht,hw.2.2 v hv t ht,zero_add]⟩
  neg_mem' {z} hz := ⟨ρ.cycles.neg_mem hz.1,
    fun g => B.neg_mem (hz.2.1 g),
    fun v hv t ht => by rw [Pi.neg_apply,hz.2.2 v hv t ht,neg_zero]⟩

variable {ρ B f S}

def splitting (ρ : DiscreteAction G M) (B : AddSubgroup M) (f : GK L →* G) : Prop :=
  Continuous f ∧ ∀ t, ∀ x ∈ B, ρ.act (f t) x = x

namespace splitting
variable (e : splitting ρ B f)

def restrict (z : pool ρ B f S) : supported S (Multiplicative B) := by
  let w : GK L →* Multiplicative B := MonoidHom.mk'
    (fun t => Multiplicative.ofAdd ⟨z.val (f t),z.prop.2.1 _⟩) (by
      intro u v
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      change z.val (f (u * v)) = z.val (f u) + z.val (f v)
      rw [map_mul,z.prop.1.2,e.2 u _ (z.prop.2.1 _)])
  refine ⟨w,?_,fun v hv t ht =>
    Multiplicative.toAdd.injective (Subtype.ext (z.prop.2.2 v hv t ht))⟩
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
    (z.prop.1.1.comp_continuous e.1) t] with u hu
  exact Multiplicative.toAdd.injective (Subtype.ext hu)

def encode (z : pool ρ B f S) :
    supported S (Multiplicative B) × ((G ⧸ f.range) → B) :=
  (e.restrict z,fun q => ⟨z.val q.out,z.prop.2.1 _⟩)

theorem injective : Function.Injective (e.encode (S := S)) := by
  intro z w h
  apply Subtype.ext
  funext g
  let q : G ⧸ f.range := g
  have ht : q.out⁻¹ * g ∈ f.range := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
  obtain ⟨t,ht⟩ := ht
  have eq : q.out * f t = g := by rw [ht,mul_inv_cancel_left]
  have hg : z.val q.out = w.val q.out :=
    congrArg Subtype.val (congrFun (congrArg Prod.snd h) q)
  have h0 : (e.restrict z).val t = (e.restrict w).val t :=
    DFunLike.congr_fun (congrArg Subtype.val (congrArg Prod.fst h)) t
  have hf : z.val (f t) = w.val (f t) :=
    congrArg (fun x : Multiplicative B => x.toAdd.val) h0
  exact (congrArg z.val eq.symm).trans (by rw [z.prop.1.2,hg,hf,← w.prop.1.2,eq])

include e
variable [Finite B] [Finite (G ⧸ f.range)]

theorem finite (S : Finset (FinPlace L)) : Finite (pool ρ B f S) := by
  have := (finite_supported S (Multiplicative B)).to_subtype
  exact Finite.of_injective _ (e.injective (S := S))

theorem bound (S : Finset (FinPlace L)) : Nat.card (pool ρ B f S) ≤
    Nat.card (supported S (Multiplicative B)) * Nat.card B ^ Nat.card (G ⧸ f.range) := by
  have := (finite_supported S (Multiplicative B)).to_subtype
  have h := Nat.card_le_card_of_injective _ (e.injective (S := S))
  rw [Nat.card_prod,Nat.card_fun] at h
  exact h

end splitting
end MRField.Ray
#print axioms MRField.Ray.splitting.bound
