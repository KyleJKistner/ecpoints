import Selmer.MixedExcisionMarked

/-!
# Identifying the retained support with the marked support

The diagrams use dependent types. The four identifications below
compare site data, filters, the diagram and the scalar trace data,
before making any matrix choices.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ActionSwitch
open DualNumber TrivSqZeroExt ContinuousFibre Boundary Subcomplex
  ScalarRealization Matrix ProjectiveTables
open scoped Selmer.Pairing

variable {k R V Λ T ι : Type*} [Field k] [CommRing R] [StarRing R]
  [Algebra k R] [FiniteDimensional k R] [AddCommGroup V] [Module R[ε] V]
  [Group Λ] [Fintype T] [Fintype ι] [DecidableEq ι]
  {A B : Sites Λ T} {N : Λ → Filter Λ} {O : ∀ a, A.D a → Filter (A.D a)}
  {P : ∀ a, B.D a → Filter (B.D a)} {L : Λ →* Module.End R[ε] V} {ξ : Λ →* k}
  {K : Diagram A L N O} {G : Diagram B L N P} {f : Translation.Form R[ε] V}
  {u : Data A ξ N O} {v : Data B ξ N P} {m : Ideal R[ε]} [m.IsMaximal]
  {x : ι → Λ → V} {Z : Matrix ι ι R}

theorem Endpoint.on_sites (h : Endpoint K f u m x Z)
    (sites : A = B) (filters : HEq O P) (diagram : HEq K G) (scalar : HEq u v) :
    Endpoint G f v m x Z := by
  subst B
  have a := eq_of_heq filters
  subst P
  have b := eq_of_heq diagram
  have c := eq_of_heq scalar
  subst G
  subst v
  exact h

end Selmer.ActionSwitch

#print axioms Selmer.ActionSwitch.Endpoint.on_sites
