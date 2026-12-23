import MRField.Release.QACornerThread

/-!
# One-step lifting for local Kummer boundary tests

The point whose boundary is prescribed can have infinite order. Only
the successive differences have to descend to the global torsion.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
namespace QACorner
open MRField
variable {M B A G : Type} [AddCommGroup M] [AddCommGroup B] [Group A]
    [Group G] [TopologicalSpace G] {D : AddMonoid.End M} {E : AddMonoid.End B}
    {ρ : DiscreteAction G B}

structure BoundaryData (D : AddMonoid.End M) (E : AddMonoid.End B) (ρ : DiscreteAction G B)
    (A : Type) [Group A] where
  pull : A →* G
  embed : M →+ B
  inj : Function.Injective embed
  commute : ∀ u, embed (D u) = E (embed u)
  stable : ρ.stable E
  divide : Function.Surjective E
  torsion : ∀ n v, (E^n) v = 0 → ∃ u, embed u = v

namespace BoundaryData
variable (d : BoundaryData D E ρ A)

def test : AddSubgroup (A → M) where
  carrier := {x | ∃ y, ∀ a, d.embed (x a) = ρ.boundary y (d.pull a)}
  zero_mem' := ⟨0,fun _ => by simp [DiscreteAction.boundary]⟩
  add_mem' := by
    rintro x z ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,fun a => by
      rw [Pi.add_apply,map_add,hu,hv]
      simp only [DiscreteAction.boundary,map_add]
      abel⟩
  neg_mem' := by
    rintro x ⟨y,hy⟩
    refine ⟨-y,fun a => ?_⟩
    rw [Pi.neg_apply,map_neg,hy]
    simp only [DiscreteAction.boundary,map_neg]
    abel

theorem closed {x : A → M} (hx : x ∈ d.test) : pointwise D x ∈ d.test := by
  obtain ⟨y,hy⟩ := hx
  refine ⟨E y,fun a => ?_⟩
  rw [DiscreteAction.boundary_map _ d.stable,← hy,← d.commute]
  rfl

theorem power (n : ℕ) (x : M) : d.embed ((D^n) x) = (E^n) (d.embed x) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih => rw [pow_succ' D,pow_succ' E,end_mul,end_mul,d.commute,ih]

theorem step {n : ℕ} {x : A → M} (hx : x ∈ d.test) (k : (pointwise D ^ n) x = 0) :
    ∃ y ∈ d.test, pointwise D y = x := by
  obtain ⟨b,hb⟩ := hx
  obtain ⟨c,hc⟩ := d.divide b
  have eq (a) : E (ρ.boundary c (d.pull a)) = d.embed (x a) := by
    rw [← DiscreteAction.boundary_map _ d.stable,hc,hb]
  have lift (a) : ∃ u, d.embed u = ρ.boundary c (d.pull a) := by
    apply d.torsion (n+1)
    rw [pow_succ,end_mul,eq,← d.power,← pointwise_power,k,Pi.zero_apply,map_zero]
  choose y hy using lift
  refine ⟨y,⟨c,hy⟩,funext fun a => d.inj ?_⟩
  change d.embed (D (y a)) = d.embed (x a)
  rw [d.commute,hy,eq]

def rule : LocalRule D A :=
  ⟨d.test,fun _ h => d.closed h,fun _ _ h => d.step h⟩

end BoundaryData
end QACorner
#print axioms QACorner.BoundaryData.closed
#print axioms QACorner.BoundaryData.step
#print axioms QACorner.BoundaryData.rule
