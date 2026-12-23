import MRField.Release.Selmer.ResidualSplitting

/-!
# Specializing residual cohomology to an ordinary complex

Transfer the cohomology cardinality using only degreewise reduction,
with two different scalar rings. No compatibility of chosen bases is
needed. For an ordinary complex of vector spaces, nondegeneracy of an
evaluation pairing on cycles gives the required rank condition.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ResidualSplitting

variable {R k P M N X Y Z : Type*} [CommRing R] [Field k]
  [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  {I : Ideal R} {a : P →ₗ[R] M} {d : M →ₗ[R] N} {b : X →ₗ[k] Y} {g : Y →ₗ[k] Z}

/-- Ordinary boundaries, viewed in the kernel of g. -/
def image (b : X →ₗ[k] Y) (g : Y →ₗ[k] Z) : Submodule k (LinearMap.ker g) :=
  (LinearMap.range b).comap (LinearMap.ker g).subtype

/-- Cohomology over the residue field. -/
abbrev ordinary (b : X →ₗ[k] Y) (g : Y →ₗ[k] Z) :=
  ↥(LinearMap.ker g) ⧸ image b g

/-- Comparison with a complex over a different ring. It suffices to
reduce and lift cochains, to detect the degree-two filtration, and to
detect cycles by reduction of their differential. -/
structure Comparison (I : Ideal R) (a : P →ₗ[R] M) (d : M →ₗ[R] N)
    (b : X →ₗ[k] Y) (g : Y →ₗ[k] Z) where
  prev : P → X
  reduce : M →+ Y
  onto_prev : Function.Surjective prev
  onto : ∀ y, g y = 0 → ∃ z, reduce z = y
  kernel : ∀ y, reduce y = 0 ↔ y ∈ I • (⊤ : Submodule R M)
  comm : ∀ x, reduce (a x) = b (prev x)
  closed : ∀ y, g (reduce y) = 0 ↔ d y ∈ I • (⊤ : Submodule R N)

/-- A common presentation of two sets by representatives. -/
private def byRepresentatives {T A B : Type*} (f : T → A) (g : T → B)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (same : ∀ x y, f x = f y ↔ g x = g y) : A ≃ B where
  toFun a := g (Function.surjInv hf a)
  invFun b := f (Function.surjInv hg b)
  left_inv _ := ((same _ _).mpr (Function.surjInv_eq hg _)).trans (Function.surjInv_eq hf _)
  right_inv _ := ((same _ _).mp (Function.surjInv_eq hf _)).trans (Function.surjInv_eq hg _)

namespace Comparison

variable (C : Comparison I a d b g)

def onCycles (x : cycles I d) : LinearMap.ker g :=
  ⟨C.reduce x.val,(C.closed _).mpr x.property⟩

theorem surjective_cycles : Function.Surjective C.onCycles := by
  intro x
  obtain ⟨y,hy⟩ := C.onto x.val x.property
  have h : g (C.reduce y) = 0 := by rw [hy]; exact x.property
  exact ⟨⟨y,(C.closed _).mp h⟩,Subtype.ext hy⟩


theorem boundaries_iff (x y : cycles I d) :
    (boundaries I a d).mkQ x = (boundaries I a d).mkQ y ↔
      (image b g).mkQ (C.onCycles x) = (image b g).mkQ (C.onCycles y) := by
  rw [class_eq,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq,
    image,Submodule.mem_comap,LinearMap.mem_range]
  change _ ↔ ∃ u, b u = C.reduce x.val - C.reduce y.val
  constructor
  · rintro ⟨z,hz⟩
    have h := (C.kernel _).mpr hz
    rw [map_sub,map_add,sub_eq_zero,C.comm] at h
    exact ⟨C.prev z,by rw [h,add_sub_cancel_right]⟩
  · rintro ⟨u,hu⟩
    obtain ⟨z,rfl⟩ := C.onto_prev u
    exact ⟨z,(C.kernel _).mp (by rw [map_sub,map_add,C.comm,hu,sub_add_cancel,sub_self])⟩

/-- The actual bijection on the cohomology sets. -/
def equiv : cohomology I a d ≃ ordinary b g :=
  byRepresentatives (boundaries I a d).mkQ ((image b g).mkQ ∘ C.onCycles)
    (boundaries I a d).mkQ_surjective
    ((image b g).mkQ_surjective.comp C.surjective_cycles) C.boundaries_iff

include C in
theorem card : Nat.card (cohomology I a d) = Nat.card (ordinary b g) :=
  Nat.card_congr C.equiv

end Comparison

variable {H Q : Type*} [AddCommGroup H] [Module R H] [AddCommGroup Q] [Module R Q]
  {a₀ : Q →ₗ[R] P} {h : H →ₗ[R] P}

/-- Equal cardinality of the ordinary degree-two cohomology and the
reduced coordinate space yields the rank input for the measured model. -/
theorem rank_of_ordinary [I.IsMaximal] [Finite (R ⧸ I)] [Finite H]
    (one : Classes I a₀ a h) (C : Comparison I a d b g)
    (eq : Nat.card (residue I H) = Nat.card (ordinary b g)) :
    Nonempty (cohomology I a₀ a ≃ₗ[R] cohomology I a d) :=
  rank_of_card one ((Nat.card_congr one.equiv.toEquiv).symm.trans (eq.trans C.card.symm))


section Pairing
variable {U V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

/-- Inject a space into values on the basis of its partner. -/
private theorem bound [Module.Finite k U] (B : V →ₗ[k] U →ₗ[k] k)
    (sep : ∀ x, (∀ y, B x y = 0) → x = 0) :
    Module.Finite k V ∧ Module.finrank k V ≤ Module.finrank k U := by
  let c := Module.finBasis k U
  let e : V →ₗ[k] (Fin (Module.finrank k U) → k) := LinearMap.pi fun i => B.flip (c i)
  have he : Function.Injective e := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hz : B x = 0 := c.ext (fun i => congrFun hx i)
    exact sep x (fun y => LinearMap.congr_fun hz y)
  refine ⟨Module.Finite.of_injective e he,?_⟩
  simpa only [Module.finrank_pi,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective he

/-- It suffices to know both radicals of the product on cycles against
the coordinate space of the opposite degree. Its left radical must
consist exactly of boundaries. Its right radical must vanish. -/
theorem ordinary_equiv_of_pairing [Module.Finite k U]
    (B : LinearMap.ker g →ₗ[k] U →ₗ[k] k)
    (left : ∀ x, (∀ y, B x y = 0) ↔ ∃ z, b z = x.val)
    (right : ∀ y, (∀ x, B x y = 0) → y = 0) :
    Nonempty (U ≃ₗ[k] ordinary b g) := by
  have le : image b g ≤ LinearMap.ker B := by
    intro x hx
    exact LinearMap.mem_ker.mpr (LinearMap.ext ((left x).mpr hx))
  let e := (image b g).liftQ B le
  have hl : ∀ z, (∀ y, e z y = 0) → z = 0 := by
    intro z
    obtain ⟨x,rfl⟩ := (image b g).mkQ_surjective z
    intro hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((left x).mp hx)
  have hr : ∀ y, (∀ z, e.flip y z = 0) → y = 0 :=
    fun y hy => right y (fun x => hy ((image b g).mkQ x))
  obtain ⟨hfin,h₁⟩ := bound e hl
  letI : Module.Finite k (ordinary b g) := hfin
  exact ⟨LinearEquiv.ofFinrankEq _ _ (le_antisymm (bound e.flip hr).2 h₁)⟩


theorem rank_of_pairing [I.IsMaximal] [Finite (R ⧸ I)] [Finite H] [Module.Finite k U]
    (one : Classes I a₀ a h) (C : Comparison I a d b g)
    (π : H →+ U) (onto : Function.Surjective π)
    (ker : ∀ x, π x = 0 ↔ x ∈ I • (⊤ : Submodule R H))
    (B : LinearMap.ker g →ₗ[k] U →ₗ[k] k)
    (left : ∀ x, (∀ y, B x y = 0) ↔ ∃ z, b z = x.val)
    (right : ∀ y, (∀ x, B x y = 0) → y = 0) :
    Nonempty (cohomology I a₀ a ≃ₗ[R] cohomology I a d) := by
  let J := I • (⊤ : Submodule R H)
  have eq (x y : H) : J.mkQ x = J.mkQ y ↔ π x = π y := by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      ← sub_eq_zero (a := π x), ← map_sub, ker]
  let coordinates := byRepresentatives J.mkQ π J.mkQ_surjective onto eq
  obtain ⟨e⟩ := ordinary_equiv_of_pairing B left right
  exact rank_of_ordinary one C (Nat.card_congr (coordinates.trans e.toEquiv))

end Pairing
end Selmer.ResidualSplitting

#print axioms Selmer.ResidualSplitting.Comparison.equiv
#print axioms Selmer.ResidualSplitting.rank_of_ordinary
#print axioms Selmer.ResidualSplitting.ordinary_equiv_of_pairing
#print axioms Selmer.ResidualSplitting.rank_of_pairing

