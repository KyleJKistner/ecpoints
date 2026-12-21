import Selmer.FibreQuotient
import Selmer.QuotientKernel
import Selmer.FibreSubgroup

/-!
# Specialization of a continuous fibre contraction

The contraction is taken over the initial ring. In degree one its specialized
matrix kernel identifies with the subgroup of continuous global cohomology
cut out by the specialized positive images. Only the specialized diagram
needs the local comparison on H⁰ and H¹.
-/

set_option autoImplicit false
noncomputable section

namespace Selmer.FibreQuotient.Data
open Boundary ContinuousFibre Subcomplex Bar

variable {B S V W Γ ι : Type*} [CommRing B] [CommRing S]
  [AddCommGroup V] [Module B V] [AddCommGroup W] [Module S W]
  [Group Γ] {L : Γ →* Module.End B V} {L' : Γ →* Module.End S W}
  {N : Γ → Filter Γ} {A : Sites Γ ι} {O : ∀ v, A.D v → Filter (A.D v)}
  {F : Diagram A L N O} {G : Diagram A L' N O}
  {φ : B →+* S} {p : V →+ W} (D : Data F G φ p)

/-- Degree-two closedness passes to the quotient on raw cochains.
This needs no comparison of the local positive terms in degree three. -/
theorem closed (y : F.Y) (hy : upper A L y.val = 0) :
    upper A L' (D.two y).val = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext a b c
    have h := congrArg p (congrArg (fun t : Three A V => t.1 a b c) hy)
    simpa only [upper,d2,two,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      Prod.fst_zero,Pi.zero_apply,map_zero,map_add,map_sub,D.act] using h
  · funext v a b c
    have h := congrArg p (congrArg (fun t : Three A V => t.2.1 v a b c) hy)
    simpa only [upper,d2,two,AddMonoidHom.coe_mk,ZeroHom.coe_mk,MonoidHom.comp_apply,
      Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,map_zero,map_add,map_sub,D.act] using h
  · funext v a b
    have h := congrArg p (congrArg (fun t : Three A V => t.2.2 v a b) hy)
    simpa only [upper,d1,two,AddMonoidHom.coe_mk,ZeroHom.coe_mk,MonoidHom.comp_apply,
      Prod.snd_zero,Pi.zero_apply,Pi.sub_apply,map_zero,map_add,map_sub,D.act] using h

variable [Finite B]

theorem quotient : QuotientKernel.Data φ F.differential₀ F.differential₁
    G.differential₀ G.differential₁ D.zero D.one D.two where
  surj := D.ring_surjective
  deg₀ := ⟨D.zero_surjective,D.zero_smul,D.zero_kernel⟩
  deg₁ := ⟨D.one_surjective,D.one_smul,D.one_kernel⟩
  deg₂ := ⟨D.two_surjective,D.two_smul,D.two_kernel⟩
  comm₀ := D.comm₀
  comm₁ := D.comm₁

variable {J C : Type*} [Fintype J] [AddCommGroup C] [Module B C]
  {g : F.Y →ₗ[B] C} {M : Matrix J J B}
  (T : Reduction.Contraction F.differential₀ F.differential₁ g (Reduction.action M))
  (loc : FibreSubgroup.Local G)

/-- Specialize the matrix, then compare its kernel with the Selmer subgroup. -/
def selmer : Duality.Kernel (M.map φ) ≃ₗ[S] FibreSubgroup.Sel G :=
  (QuotientKernel.equiv T D.quotient).symm.trans (FibreSubgroup.equiv G loc)

/-- A lift of a specialized kernel vector can be included over the initial
ring and then specialized. Its global component represents the Selmer class. -/
theorem selmer_apply (x : J → B) (hx : Normalize.differential (M.map φ) (φ ∘ x) = 0) :
    (D.selmer T loc ⟨φ ∘ x,hx⟩).val =
      (FibreSubgroup.boundaries L' N).mkQ (FibreSubgroup.globalPart G
        ⟨D.one (T.i₁ x),QuotientKernel.incl_cycle T D.quotient x hx⟩) := by
  change (FibreSubgroup.equiv G loc
    ((QuotientKernel.equiv T D.quotient).symm ⟨φ ∘ x,hx⟩)).val = _
  rw [QuotientKernel.equiv_symm_apply]
  rfl

/-- In the other direction project a cochain lift by the contraction.
Only its image in the specialized fibre is required to be closed. -/
theorem selmer_symm_apply (x : F.X) (hx : G.differential₁ (D.one x) = 0) :
    ((D.selmer T loc).symm (FibreSubgroup.equiv G loc
      (FibreSubgroup.cycleClass G.differential₀ G.differential₁ ⟨D.one x,hx⟩))).val =
        φ ∘ T.p₁ x := by
  let c := FibreSubgroup.cycleClass G.differential₀ G.differential₁ ⟨D.one x,hx⟩
  exact (congrArg (fun y => (QuotientKernel.equiv T D.quotient y).val)
    ((FibreSubgroup.equiv G loc).symm_apply_apply c)).trans
      (QuotientKernel.equiv_apply T D.quotient x hx)

end Selmer.FibreQuotient.Data

#print axioms Selmer.FibreQuotient.Data.closed
#print axioms Selmer.FibreQuotient.Data.quotient
#print axioms Selmer.FibreQuotient.Data.selmer
#print axioms Selmer.FibreQuotient.Data.selmer_apply
#print axioms Selmer.FibreQuotient.Data.selmer_symm_apply
