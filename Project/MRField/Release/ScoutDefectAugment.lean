import MRField.Release.MRScout.Defect

/-!
# Count local coboundaries without forming local quotients

Add one independent constant from H at each place to the source
of localization. The kernel of this larger map projects to the
fixed-support space. The kernel of the projection is bounded by
the local fixed spaces.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace MRScout.Defect
open Module LinearMap Function

variable {k X L T D : Type} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (P F : Submodule k X) [FiniteDimensional k P] [FiniteDimensional k F]
    (loc : P →ₗ[k] L) (edge : T →ₗ[k] L)
    (test : ∀ x : P, ∀ t, loc x + edge t = 0 → x.val ∈ F)

omit [FiniteDimensional k L] in
include test in
theorem extra_kernel :
    finrank k (ker (loc.coprod edge)) ≤ finrank k F + finrank k (ker edge) := by
  let E := ker (loc.coprod edge)
  let r : E →ₗ[k] F := (P.subtype.comp ((fst k P T).comp E.subtype)).codRestrict F
    (fun y => test y.val.1 y.val.2 (mem_ker.mp y.property))
  have eq (y : ker r) : y.val.val.1 = 0 :=
    Subtype.ext (congrArg (fun t : F => t.val) (mem_ker.mp y.property))
  let j : ker r →ₗ[k] ker edge :=
    (((snd k P T).comp E.subtype).comp (ker r).subtype).codRestrict _ (fun y => by
      have e : loc y.val.val.1 + edge y.val.val.2 = 0 := mem_ker.mp y.val.property
      rw [eq,map_zero,zero_add] at e
      exact mem_ker.mpr e)
  have ji : Injective j := by
    intro y z e
    exact Subtype.ext (Subtype.ext (Prod.ext ((eq y).trans (eq z).symm) (congrArg Subtype.val e)))
  have hi := Submodule.finrank_le (range r)
  have hj := finrank_le_finrank_of_injective ji
  exact r.finrank_range_add_finrank_ker.symm.le.trans (Nat.add_le_add hi hj)

include test in
theorem with_constants (pair : D →ₗ[k] Dual k L)
    (orth : ∀ x y, pair y (loc x) = 0)
    (trivial : ∀ t y, pair y (edge t) = 0)
    (C : ℕ) (bound : finrank k (ker edge) ≤ finrank k D + C) :
    finrank k P + finrank k T ≤ finrank k (ker pair) + finrank k L + finrank k F + C := by
  have e := orthogonal_loss (loc.coprod edge) pair (fun x y => by
    change pair y (loc x.1 + edge x.2) = 0
    rw [map_add,orth,trivial,add_zero])
  have h := extra_kernel P F loc edge test
  rw [Module.finrank_prod] at e
  omega

end MRScout.Defect
#print axioms MRScout.Defect.extra_kernel
#print axioms MRScout.Defect.with_constants
