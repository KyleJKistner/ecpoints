import MRField.Release.Selmer.ArithDualCup

/-!
# From compact Poitou–Tate to both residual radical tests

The only duality map here is the untraced cup product on ordinary
cohomology. A generator in scalar compact degree three and injectivity
of the trace on that cohomology suffice. There is no finiteness
assumption on the global or compact cochain spaces.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithDual
open Filter Primitive Boundary Bar ResidualRows ContinuousFibre
  ContinuousTail ResidualSplitting ScalarRealization.Compact Subcomplex

variable {k : Type*} [Field k]

theorem right_separates {X Y D : Type*} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup D] [Module k D]
    (φ : X →ₗ[k] Y →ₗ[k] D) (onto : Function.Surjective φ)
    {d : D} (nz : d ≠ 0) (y : Y) (test : ∀ x, φ x y = 0) : y = 0 := by
  let b := Module.Basis.ofVectorSpace k Y
  apply b.ext_elem_iff.mpr
  intro i
  obtain ⟨x,hx⟩ := onto ((b.coord i).smulRight d)
  have e := test x
  rw [hx,LinearMap.smulRight_apply] at e
  rw [← b.coord_apply,← b.coord_apply,map_zero]
  exact (smul_eq_zero.mp e).resolve_right nz

variable {W Γ S : Type*} [AddCommGroup W] [Module k W] [Group Γ]
  {N : Γ → Filter Γ} {A : Sites Γ S} {L : Γ →* Module.End k W}
  {O : ∀ v, A.D v → Filter (A.D v)} (G : Diagram A L N O)
  [StarRing k] [TrivialStar k] {f : Translation.Form k W} {χ : Γ →* k}
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
  {tr : A.Top k →ₗ[k] k}
  (detect : ∀ z ∈ Z A χ N O, tr z = 0 → z ∈ B A χ N O)

include detect in
theorem compact_of_injective (pt : Function.Injective (compactCup G sim)) :
    CompactDuality A L N O f tr := by
  intro c h hc hh dc dh test
  let z := compactCycle G c h hc hh dc dh
  suffices compactClass G z = 0 from (class_zero G z).mp this
  apply pt
  rw [map_zero]
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (placeBoundaries L N).mkQ_surjective x
  exact (cycleCup_zero G sim z y).mpr (detect _ (table_closed G sim z y)
    (test _ y.property.1 y.property.2))

include detect in
theorem global_of_surjective (pt : Function.Surjective (compactCup G sim))
    {d : H3 A χ N O} (nz : d ≠ 0) : GlobalDuality A L N O f tr := by
  intro a ha da test
  let x : placeCycles L N := ⟨a,ha,da⟩
  have h : (placeBoundaries L N).mkQ x = 0 := by
    apply right_separates (compactCup G sim) pt nz
    intro z
    obtain ⟨u,rfl⟩ := cls_surjective (compactD G 0) (compactD G 1) z
    obtain ⟨dc,dh⟩ := (closed_iff G _).mp u.property
    exact (cycleCup_zero G sim u x).mpr (detect _ (table_closed G sim u x)
      (test _ _ (gl_lc G u.val) (loc_lc G u.val) dc dh))
  obtain ⟨w,hw⟩ := (Submodule.Quotient.mk_eq_zero (placeBoundaries L N)).mp h
  exact ⟨w,hw.symm⟩

omit [StarRing k] [TrivialStar k] in
theorem nonzero_class (kill : Descends A χ tr N O) {z : A.Top k}
    (hz : z ∈ Z A χ N O) (ht : tr z ≠ 0) :
    scalarClass A χ N O ⟨z,hz⟩ ≠ 0 :=
  fun e => ht (zero_on_B kill
    ((Submodule.Quotient.mk_eq_zero ((B A χ N O).comap (Z A χ N O).subtype)).mp e))

include detect in
theorem duality_of_bijective (kill : Descends A χ tr N O)
    {z : A.Top k} (hz : z ∈ Z A χ N O) (ht : tr z ≠ 0)
    (pt : Function.Bijective (compactCup G sim)) :
    CompactDuality A L N O f tr ∧ GlobalDuality A L N O f tr :=
  ⟨compact_of_injective G sim detect pt.1,global_of_surjective G sim detect pt.2
    (nonzero_class kill hz ht)⟩

end Selmer.ArithDual

#print axioms Selmer.ArithDual.compact_of_injective
#print axioms Selmer.ArithDual.global_of_surjective
#print axioms Selmer.ArithDual.duality_of_bijective
