import Bridge.PowerLocalTameCycl

/-!
# The unique character of the residue-field units on tame inertia

The mod-q cyclotomic character maps rational inertia onto all units.
Consequently the kernel theorem identifies the restriction of any
abelian p-group character with a unique homomorphism on these units.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 3600
namespace ECPoints.PowerLocal.TameCycl
open OAI.NumberTheory.RankCircuits.XL North
open Function
open scoped Classical

variable (p q : Nat.Primes)

def residue : (inertia q) →* (ZMod q.val)ˣ :=
  (North.cycl₁ q).comp ((North.loc q).comp (inertia q).subtype)

theorem residue_onto : Surjective (residue q) := by
  let x := North.cycl₁ q (North.loc q (tau q))
  have card : orderOf x = q.val - 1 :=
    (IsPrimitiveRoot.coe_units_iff.mp (primitive_cycl₁_tau q)).eq_orderOf.symm
  have top : Subgroup.zpowers x = ⊤ := by
    apply (Subgroup.card_eq_iff_eq_top _).mp
    rw [Nat.card_zpowers,card,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,
      Nat.totient_prime q.property]
  apply MonoidHom.range_eq_top.mp
  have h : x ∈ (residue q).range := ⟨⟨tau q,tau_mem q⟩,rfl⟩
  exact top_unique (top ▸ Subgroup.zpowers_le_of_mem h)

variable {G : Type*} [CommGroup G] [Finite G] (hne : q ≠ p) (hp : IsPGroup p.val G)
  (f : North.GQ →* G) (lc : IsLocallyConstant f)

include hne hp lc in
theorem factor :
    ∃! t : (ZMod q.val)ˣ →* G,
      ∀ i ∈ inertia q, t (North.cycl₁ q (North.loc q i)) = f (North.loc q i) := by
  let F := f.comp ((North.loc q).comp (inertia q).subtype)
  have ker : (residue q).ker ≤ F.ker :=
    fun i hi => kernel p q hne hp f lc i.val i.property hi
  let u : {u : inertia q →* G // (residue q).ker ≤ u.ker} := ⟨F,ker⟩
  let e := (residue q).liftOfSurjective (G₃ := G) (residue_onto q)
  have hs (i : inertia q) : e u (residue q i) = F i :=
    MonoidHom.liftOfRightInverse_comp_apply (residue q) _
      (rightInverse_surjInv (residue_onto q)) u i
  refine ⟨e u,fun i hi => hs ⟨i,hi⟩,?_⟩
  intro t ht
  apply MonoidHom.ext
  intro x
  obtain ⟨i,rfl⟩ := residue_onto q x
  exact (ht i.val i.property).trans (hs i).symm

end ECPoints.PowerLocal.TameCycl

#print axioms ECPoints.PowerLocal.TameCycl.residue_onto
#print axioms ECPoints.PowerLocal.TameCycl.factor
