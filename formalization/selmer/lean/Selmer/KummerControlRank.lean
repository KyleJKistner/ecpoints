import Selmer.KummerControlDiagonal
import Selmer.RowsPlaces
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Residual local dimensions from the two-term presentation

The relation matrix vanishes modulo π. Consequently the residual H⁰
and the image in H¹ have dimensions equal to the two free ranks. The
latter computes the positive subspace used in the ordinary Tate test.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.KummerControl
open Filter Bar FibreSubgroup ContinuousFibre ResidualRows

variable {R k T V W G X Y ι : Type*} [CommRing R] [Field k]
  [AddCommGroup T] [Module R T] [AddCommGroup V] [Module k V] [Group G]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup W] [Module k W] {π : R} {L : G →* Module.End R T}
  {L' : G →* Module.End k V} {N : G → Filter G}
  {P : Submodule R (H π L N)} {A : Lattice π L N} {D : Presentation P X Y}

theorem rank_of_columns [Fintype ι] (ρ : R →+* k) (onto : Function.Surjective ρ)
    (kill : ρ π = 0) (q : X →+ W) (smul : ∀ a x, q (a • x) = ρ a • q x)
    (ker : ∀ x, q x = 0 → ∃ y, x = π • y)
    (U : Submodule k W) (image : ∀ w, w ∈ U ↔ ∃ x, q x = w) (e : Basis ι R X) :
    Module.finrank k U = Fintype.card ι := by
  let u : X →+ U := q.codRestrict U.toAddSubgroup (fun x => (image _).mpr ⟨x,rfl⟩)
  have us (a : R) (x : X) : u (a • x) = ρ a • u x := Subtype.ext (smul a x)
  have uk (x : X) (hx : u x = 0) : ∃ y, x = π ^ 1 • y := by
    rw [pow_one]
    exact ker x (congrArg Subtype.val hx)
  have ind := independent_of_kernel ρ onto (show ρ (π ^ 1) = 0 by rw [pow_one,kill]) u us uk e
  have span : ⊤ ≤ Submodule.span k (Set.range (fun i => u (e i))) := by
    intro w _
    obtain ⟨x,hx⟩ := (image w.val).mp w.property
    rw [← show u x = w from Subtype.ext hx]
    clear hx
    induction e.mem_span x using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact Submodule.subset_span ⟨i,rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul a b _ hb => rw [us]; exact Submodule.smul_mem _ _ hb
  exact Module.finrank_eq_card_basis (Basis.mk ind span)

namespace Presentation.Lift

variable (U : D.Lift A) (min : D.Minimal) (Q : Level π 1 L L')
    (kill : Q.ρ π = 0) [Fintype ι]

include U min Q kill in
theorem fixed_rank (e : Basis ι R X) :
    Module.finrank k (LinearMap.ker (FibreSubgroup.principal L')) = Fintype.card ι := by
  let q := Q.p.comp U.a.toAddMonoidHom
  have smul (r : R) (x : X) : q (r • x) = Q.ρ r • q x := by
    change Q.p (U.a (r • x)) = _
    rw [map_smul,Q.smul]
    rfl
  refine rank_of_columns Q.ρ Q.surj kill q smul ?_ _ ?_ e
  · intro x hx
    obtain ⟨w,hw⟩ := (Q.kernel _).mp hx
    simpa using U.reflect_zero min 1 x w hw
  · intro v
    constructor
    · exact (U.atPlace Q).zero v
    · rintro ⟨x,rfl⟩
      change d0 L' (Q.p (U.a x)) = 0
      rw [← Q.principal_map]
      change Q.p ∘ (A.delta (U.a x)).val = 0
      obtain ⟨y,hy⟩ := min.divisible x
      rw [U.chain,hy,map_smul]
      funext g
      change Q.p (π • (U.b y).val g) = 0
      rw [Q.smul,kill,zero_smul]

def reduceCycles : Y →+ placeCycles L' N where
  toFun y := ⟨Q.p ∘ (U.b y).val,Q.continuous _ (U.b y).property.1,Q.closed (U.b y)⟩
  map_zero' := by rw [map_zero]; exact Subtype.ext (funext fun _ => map_zero Q.p)
  map_add' _ _ := by rw [map_add]; exact Subtype.ext (funext fun _ => map_add Q.p _ _)

include min kill in
theorem positive_rank (e : Basis ι R Y) :
    Module.finrank k (placeImage L' N (U.positive Q).u1) = Fintype.card ι := by
  let proj := (placeBoundaries L' N).mkQ
  let q := proj.toAddMonoidHom.comp (U.reduceCycles Q)
  have smul (r : R) (x : Y) : q (r • x) = Q.ρ r • q x := by
    change proj (U.reduceCycles Q (r • x)) = Q.ρ r • proj (U.reduceCycles Q x)
    rw [← map_smul]
    apply congrArg proj
    apply Subtype.ext
    change Q.p ∘ (U.b (r • x)).val = _
    rw [map_smul]
    exact funext fun g => Q.smul r ((U.b x).val g)
  refine rank_of_columns Q.ρ Q.surj kill q smul ?_ _ ?_ e
  · intro y hy
    obtain ⟨v,hv⟩ := (Submodule.Quotient.mk_eq_zero (placeBoundaries L' N)).mp
      (show proj (U.reduceCycles Q y) = 0 from hy)
    obtain ⟨x,rfl⟩ := Q.onto v
    obtain ⟨s,w,_,hw,_⟩ := U.congruence 1 y x (by
      intro g
      apply (Q.kernel _).mp
      rw [map_sub,sub_eq_zero]
      exact congrFun (hv.trans (Q.principal_map x).symm) g)
    obtain ⟨z,hz⟩ := min.divisible s
    rw [hz,pow_one] at hw
    exact ⟨w + z,by rw [smul_add,← hw,sub_add_cancel]⟩
  · intro w
    constructor
    · rintro ⟨z,⟨y,hy⟩,rfl⟩
      exact ⟨y,congrArg proj (show U.reduceCycles Q y = z from Subtype.ext hy)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨U.reduceCycles Q y,⟨y,rfl⟩,rfl⟩

end Presentation.Lift
end Selmer.KummerControl

#print axioms Selmer.KummerControl.Presentation.Lift.fixed_rank
#print axioms Selmer.KummerControl.Presentation.Lift.positive_rank

namespace Selmer.KummerControl.Diagonal
open ResidualRows

variable {R k T V G I J : Type*} [CommRing R] [Field k]
  [AddCommGroup T] [Module R T] [AddCommGroup V] [Module k V] [Group G]
  {π : R} {L : G →* Module.End R T} {L' : G →* Module.End k V} {N : G → Filter G}
  {P : Submodule R (H π L N)} [Fintype I] [Fintype J]

/-- Local duality and Euler characteristic only have to compute the
ambient rank in terms of the fixed space and the free Kummer rank. -/
theorem dimension (n : I → ℕ) (e : P ≃ₗ[R] group π n J)
    (sat : ∀ c : H π L N, π • c ∈ P → c ∈ P) (A : Lattice π L N)
    (reg : Function.Injective (fun x : R => π • x))
    (Q : Level π 1 L L') (kill : Q.ρ π = 0)
    (euler : Module.finrank k (PlaceH1 L' N) =
      2 * Module.finrank k (LinearMap.ker (FibreSubgroup.principal L')) +
      2 * Fintype.card J) :
    Module.finrank k (PlaceH1 L' N) =
      2 * Module.finrank k (placeImage L' N ((lift n e sat A).positive Q).u1) := by
  classical
  let U := lift n e sat A
  have h := minimal n e sat reg
  rw [euler,U.fixed_rank h Q kill (Pi.basisFun R I),
    U.positive_rank h Q kill ((Pi.basisFun R J).prod (Pi.basisFun R I)),
    Fintype.card_sum,mul_add,add_comm]

end Selmer.KummerControl.Diagonal

#print axioms Selmer.KummerControl.Diagonal.dimension
