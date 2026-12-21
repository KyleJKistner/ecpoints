import Selmer.Surj

/-!
# The compact degree-three adjoint on continuous cochains

For a degree-zero invariant the group action in the second slot of
the cup product disappears. Pairing every value with that invariant
is therefore a map of cochains to the scalar twist. This constructs
the actual map whose injectivity gives TopDuality.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ContinuousTail
open Filter Primitive Boundary ContinuousFibre ResidualSplitting Extension
  Bar RawFibre Subcomplex

variable {k V Λ S : Type*} [Field k] [StarRing k] [TrivialStar k]
    [AddCommGroup V] [Module k V] [Group Λ]
    {A : Sites Λ S} {L : Λ →* Module.End k V}
    {N : Λ → Filter Λ} {O : ∀ v, A.D v → Filter (A.D v)}
    (G : Diagram A L N O) (f : Translation.Form k V) (tr : A.Top k →ₗ[k] k)

/-- The same trace and the same coefficient pairing as in degrees (2,1). -/
def topCup : CompactCo G 2 →ₗ[k] (globalH0 L →ₗ[k] k) :=
  LinearMap.mk₂ k (fun z x => tr
    (fun g h i => f.pair (z.1.val (g,h,i,PUnit.unit)) x.val,
     fun v g h => f.pair ((z.2 v).val (g,h,PUnit.unit)) x.val))
    (by
      intro z w x
      rw [← map_add]
      apply congrArg tr
      refine Prod.ext ?_ ?_
      · funext g h i
        exact f.add _ _ _
      · funext v g h
        exact f.add _ _ _)
    (by
      intro r z x
      rw [← map_smul]
      apply congrArg tr
      refine Prod.ext ?_ ?_
      · funext g h i
        exact f.smul _ _ _
      · funext v g h
        exact f.smul _ _ _)
    (by
      intro z x y
      rw [← map_add]
      apply congrArg tr
      refine Prod.ext ?_ ?_
      · funext g h i
        exact Bar.add_right f _ _ _
      · funext v g h
        exact Bar.add_right f _ _ _)
    (by
      intro r z x
      rw [← map_smul]
      apply congrArg tr
      refine Prod.ext ?_ ?_
      · funext g h i
        simp only [Submodule.coe_smul,f.smul_right,star_trivial,Prod.smul_fst,Pi.smul_apply,
          smul_eq_mul]
      · funext v g h
        simp only [Submodule.coe_smul,f.smul_right,star_trivial,Prod.smul_snd,Pi.smul_apply,
          smul_eq_mul])

variable {f tr} {χ : Λ →* k} (kill : Descends A χ tr N O)
    (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)

include kill sim in
theorem topCup_boundary (z : CompactCo G 1) (x : globalH0 L) :
    topCup G f tr (compactD G 1 z) x = 0 := by
  let u (a : V) := f.pair a x.val
  have act (g : Λ) (a : V) : f.pair (L g a) x.val = χ g * f.pair a x.val := by
    simpa only [x.property g] using sim g a x.val
  let a := fun g h => u (z.1.val (g,h,PUnit.unit))
  let b := fun v g => u ((z.2 v).val (g,PUnit.unit))
  have ha : LC₂ N a := by
    intro g h
    obtain ⟨U,hU,W,hW,e⟩ := unpack2_lc z.1.property g h
    exact ⟨U,hU,W,hW,fun i hi j hj => congrArg u (e i hi j hj)⟩
  have hb (v : S) : LC₁ (O v) (b v) := by
    intro g
    have ht : Tendsto (fun h : A.D v => ((h,PUnit.unit) : Args (A.D v) 1))
        (O v g) (argFilter (O v) 1 (g,PUnit.unit)) :=
      both tendsto_id (tendsto_pure.mpr (Eventually.of_forall fun _ => rfl))
    exact (ht.eventually ((z.2 v).property _)).mono fun _ h => congrArg u h
  change tr (fun g h i => f.pair (bar L 2 z.1.val (g,h,i,PUnit.unit)) x.val,
    fun v g h => f.pair (z.1.val (A.loc v g,A.loc v h,PUnit.unit) -
      bar (L.comp (A.loc v)) 1 (z.2 v).val (g,h,PUnit.unit)) x.val) = 0
  rw [← kill a b ha hb]
  apply congrArg tr
  refine Prod.ext ?_ ?_
  · funext g h i
    simp only [bar,internal,Bar.sub_left,act,cob,s2,Boundary.d₂,a,u]
    abel
  · funext v g h
    simp only [bar,internal,Bar.sub_left,act,cob,Pi.sub_apply,Sites.restrict₂,s1,
      MonoidHom.comp_apply,a,b,u]
    abel


private def onOrdinary {X Y Z D : Type*} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    [AddCommGroup D] [Module k D]
    (a : X →ₗ[k] Y) (b : Y →ₗ[k] Z) (p : Y →ₗ[k] D)
    (hp : ∀ x, p (a x) = 0) : ordinary a b →ₗ[k] D :=
  (image a b).liftQ (p.comp (LinearMap.ker b).subtype) (by
    rintro z ⟨w,hw⟩
    change p z.val = 0
    exact (congrArg p hw).symm.trans (hp w))

/-- The map induced on compact cohomology by the (3,0) cup product. -/
def topAdjoint : CompactH3 G →ₗ[k] (globalH0 L →ₗ[k] k) :=
  onOrdinary (compactD G 1) (compactD G 2) (topCup G f tr)
    (fun w => LinearMap.ext (topCup_boundary G kill sim w))

theorem topDuality_of_injective (h : Function.Injective (topAdjoint G kill sim)) :
    TopDuality G := ⟨_,h⟩

end Selmer.ContinuousTail

#print axioms Selmer.ContinuousTail.topAdjoint
#print axioms Selmer.ContinuousTail.topDuality_of_injective
