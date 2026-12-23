import MRField.RealRows

/-! # Pointwise surjectivity bounds the cardinality of a local restriction image -/
noncomputable section
set_option autoImplicit false
namespace MRField.Detection.Actual
open MRChecks
open scoped Classical
variable {G M D : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] [Group D]
    {p : ℕ} [hp : Fact p.Prime] {φ : G →* D}
    {ρ : DiscreteAction G M} {H : AddSubgroup M} {E : AddSubgroup (G → M)}
    [Finite E] (a : Actual p φ ρ H E)

theorem sees {T : Type} [AddCommGroup T] (f : (G → M) →+ T)
    (g : G) (h : ∀ z z' : G → M, f z = f z' → z g = z' g)
    (hs : Function.Surjective (a.rows.x g)) :
    Nat.card H ≤ Nat.card (E.map f) := by
  have : Finite (E.map f) := by
    let r := fun z : E => (⟨f z.val,z.val,z.prop,rfl⟩ : E.map f)
    have hr : Function.Surjective r := by
      rintro ⟨_,z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,rfl⟩
    exact Finite.of_surjective r hr
  choose x hx using hs
  let q : H → E.map f := fun y =>
    ⟨f (x y).val,(x y).val,(x y).prop,rfl⟩
  apply Nat.card_le_card_of_injective q
  intro y z he
  have e : a.rows.x g (x y) = a.rows.x g (x z) :=
    Subtype.ext (h _ _ (congrArg Subtype.val he))
  exact (hx y).symm.trans (e.trans (hx z))

end MRField.Detection.Actual
#print axioms MRField.Detection.Actual.sees
