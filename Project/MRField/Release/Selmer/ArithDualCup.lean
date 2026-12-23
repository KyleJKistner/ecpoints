import MRField.Release.Selmer.ArithDualComplex
import MRField.Release.Selmer.MixedTraceModel

/-!
# The ordinary compact cup product

The target of the product is compact H³ of the scalar twist. This
construction uses no trace or local invariant and no positive condition.
The correction component has the positive sign in bidegree (2,1).
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithDual
open Filter Primitive Boundary Bar ResidualRows ContinuousFibre
  ContinuousTail ResidualSplitting ScalarRealization.Compact

variable {k : Type*} [Field k]

section Quotient
variable {X Y D : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup D] [Module k D] (P : Submodule k X) (Q : Submodule k Y)
  (φ : X →ₗ[k] Y →ₗ[k] D)
  (left : ∀ x ∈ P, ∀ y, φ x y = 0)
  (right : ∀ y ∈ Q, ∀ x, φ x y = 0)

def descend : (X ⧸ P) →ₗ[k] (Y ⧸ Q) →ₗ[k] D := by
  let ψ : X →ₗ[k] (Y ⧸ Q) →ₗ[k] D :=
    { toFun := fun x => Q.liftQ (φ x) (fun y hy => right y hy x)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro z
        obtain ⟨u,rfl⟩ := Q.mkQ_surjective z
        exact LinearMap.congr_fun (map_add φ x y) u
      map_smul' := by
        intro r x
        apply LinearMap.ext
        intro z
        obtain ⟨u,rfl⟩ := Q.mkQ_surjective z
        exact LinearMap.congr_fun (map_smul φ r x) u }
  exact P.liftQ ψ (by
    intro x hx
    apply LinearMap.ext
    intro z
    obtain ⟨u,rfl⟩ := Q.mkQ_surjective z
    exact left x hx u)

def descendFirst {U V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V]
    [Module k V] (a : U →ₗ[k] X) (b : X →ₗ[k] V)
    (ψ : LinearMap.ker b →ₗ[k] Y →ₗ[k] D)
    (lhs : ∀ z ∈ image a b, ∀ y, ψ z y = 0)
    (rhs : ∀ y ∈ Q, ∀ z, ψ z y = 0) :
    ordinary a b →ₗ[k] (Y ⧸ Q) →ₗ[k] D :=
  descend (image a b) Q ψ lhs rhs

end Quotient

variable {W Γ S : Type*} [AddCommGroup W] [Module k W] [Group Γ]
  {N : Γ → Filter Γ} {A : Sites Γ S} {L : Γ →* Module.End k W}
  {O : ∀ v, A.D v → Filter (A.D v)} (G : Diagram A L N O)
  [StarRing k] {f : Translation.Form k W} {χ : Γ →* k}
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)

def table (f : Translation.Form k W) (z : CompactZ2 G) (x : placeCycles L N) : A.Top k :=
  (cup21 f L (gl G z.val) x.val,
   fun v => cup11 f (L.comp (A.loc v)) (loc G z.val v) (res A x.val v))

omit [StarRing k] in
theorem res_closed (x : placeCycles L N) (v : S) :
    d1 (L.comp (A.loc v)) (res A x.val v) = 0 := by
  funext g h
  simpa only [d1,res,MonoidHom.comp_apply,Function.comp_apply,map_mul,Pi.zero_apply]
    using congrFun (congrFun x.property.2 (A.loc v g)) (A.loc v h)

include sim in
theorem table_closed (z : CompactZ2 G) (x : placeCycles L N) :
    table G f z x ∈ Z A χ N O := by
  obtain ⟨dc,dh⟩ := (closed_iff G _).mp z.property
  refine ⟨?_,?_,?_,?_⟩
  · intro g h i
    obtain ⟨U,hU,V,hV,eq⟩ := gl_lc G z.val g h
    obtain ⟨P,hP,Q,hQ,mul⟩ := G.mul g h _ (G.act (g*h))
    refine ⟨U ∩ P,inter_mem hU hP,V ∩ Q,inter_mem hV hQ,_,x.property.1 i,?_⟩
    intro g' hg h' hh i' hi
    have he : L (g'*h') = L (g*h) := mul g' hg.2 h' hh.2
    change x.val i' = x.val i at hi
    simp only [table,cup21,eq g' hg.1 h' hh.1,he,hi]
  · intro v g h
    refine ⟨_,(loc_lc G z.val v g).and (G.action v g),_,G.res1 x.property.1 v h,?_⟩
    intro a ha b hb
    change loc G z.val v a = loc G z.val v g ∧
      (L.comp (A.loc v)) a = (L.comp (A.loc v)) g at ha
    change res A x.val v b = res A x.val v h at hb
    change cup11 _ _ _ _ _ _ = cup11 _ _ _ _ _ _
    rw [cup11,ha.1,ha.2,hb,cup11]
  · funext g h i j
    change d₃ χ (cup21 f L (gl G z.val) x.val) g h i j = 0
    rw [ExcisionTrace.global_left f L χ sim _ _ dc,x.property.2]
    simp
  · intro v g h i
    change s2 (χ.comp (A.loc v))
      (cup11 f (L.comp (A.loc v)) (loc G z.val v) (res A x.val v)) g h i = _
    rw [leibniz11 _ _ _ (fun a => sim (A.loc v a)),dh v,res_closed x v]
    simp [table,cup21,cup12,res,Sites.restrict₂]

include sim in
theorem table_right (z : CompactZ2 G) (x : placeCycles L N)
    (hx : x ∈ placeBoundaries L N) : table G f z x ∈ B A χ N O := by
  obtain ⟨dc,dh⟩ := (closed_iff G _).mp z.property
  obtain ⟨u,hu⟩ := hx
  refine ⟨cup20 f L (gl G z.val) u,fun v => cup10 f (L.comp (A.loc v))
    (loc G z.val v) u,?_,?_,?_⟩
  · intro g h
    obtain ⟨P,hP,Q,hQ,mul⟩ := G.mul g h _ (G.act (g*h))
    obtain ⟨U,hU,V,hV,e⟩ := gl_lc G z.val g h
    refine ⟨P ∩ U,inter_mem hP hU,Q ∩ V,inter_mem hQ hV,?_⟩
    intro a ha b hb
    have hL : L (a*b) = L (g*h) := mul a ha.1 b hb.1
    rw [cup20,hL,e a ha.2 b hb.2,cup20]
  · intro v g
    exact ((loc_lc G z.val v g).and (G.action v g)).mono fun _ h =>
      by simp only [cup10,h.1,h.2]
  · unfold table
    rw [hu]
    refine Prod.ext (BarSymmetry.leibniz20 f L χ sim _ _ dc).symm ?_
    funext v
    change A.restrict₂ _ v - s1 (χ.comp (A.loc v))
      (cup10 f (L.comp (A.loc v)) (loc G z.val v) u) = _
    rw [leibniz10 _ _ _ (fun a => sim (A.loc v a)),dh v]
    funext g h
    simp [cup20,cup11,bd,res,d0,Sites.restrict₂]

include sim in
theorem table_left (z : CompactZ2 G) (hz : z ∈ CompactB2 G) (x : placeCycles L N) :
    table G f z x ∈ B A χ N O := by
  obtain ⟨u,hu⟩ := hz
  change compactD G 0 u = z.val at hu
  let a := unpack1 u.1
  let w := fun v => (u.2 v).val PUnit.unit
  refine ⟨cup11 f L a x.val,
    fun v => cup01 f (L.comp (A.loc v)) (w v) (res A x.val v),?_,?_,?_⟩
  · intro g h
    refine ⟨_,(unpack1_lc u.1 g).and (G.act g),_,x.property.1 h,?_⟩
    intro i hi j hj
    change a i = a g ∧ L i = L g at hi
    change x.val j = x.val h at hj
    rw [cup11,hi.1,hi.2,hj,cup11]
  · intro v g
    exact (G.res1 x.property.1 v g).mono fun _ h => congrArg (f.pair (w v)) h
  · unfold table
    rw [← hu,(boundary G u).1,(boundary G u).2]
    refine Prod.ext ?_ ?_
    · change s2 χ (cup11 f L a x.val) = cup21 f L (d1 L a) x.val
      rw [leibniz11 f L χ sim,x.property.2]
      funext i j l
      simp [cup12]
    · funext v
      change A.restrict₂ _ v - s1 (χ.comp (A.loc v))
        (cup01 f (L.comp (A.loc v)) (w v) (res A x.val v)) = _
      rw [leibniz01 _ _ _ (fun i => sim (A.loc v i)),res_closed x v]
      funext i j
      simp [cup11,cup02,bd,res,sub_left,Sites.restrict₂,a,w]

variable [TrivialStar k]

abbrev scalarClass (A : Sites Γ S) (χ : Γ →* k) (N : Γ → Filter Γ)
    (O : ∀ v, A.D v → Filter (A.D v)) :
    Z A χ N O →ₗ[k] H3 A χ N O :=
  ((B A χ N O).comap (Z A χ N O).subtype).mkQ

def cycleCup : CompactZ2 G →ₗ[k] placeCycles L N →ₗ[k] H3 A χ N O :=
  LinearMap.mk₂ k (fun z x => scalarClass A χ N O ⟨table G f z x,table_closed G sim z x⟩)
    (by
      intro a b x
      rw [← map_add]
      apply congrArg (scalarClass A χ N O)
      refine Subtype.ext (Prod.ext ?_ ?_)
      · funext i j l
        exact f.add _ _ _
      · funext v i j
        exact f.add _ _ _)
    (by
      intro r a x
      rw [← map_smul]
      apply congrArg (scalarClass A χ N O)
      refine Subtype.ext (Prod.ext ?_ ?_)
      · funext i j l
        exact f.smul _ _ _
      · funext v i j
        exact f.smul _ _ _)
    (by
      intro a x y
      rw [← map_add]
      apply congrArg (scalarClass A χ N O)
      refine Subtype.ext (Prod.ext ?_ ?_)
      · funext i j l
        simp only [table,cup21,Submodule.coe_add,Prod.fst_add,Pi.add_apply,map_add,Bar.add_right]
      · funext v i j
        simp only [table,cup11,res,Function.comp_apply,Submodule.coe_add,Prod.snd_add,
          Pi.add_apply,map_add,Bar.add_right])
    (by
      intro r a x
      rw [← map_smul]
      apply congrArg (scalarClass A χ N O)
      refine Subtype.ext (Prod.ext ?_ ?_)
      · funext i j l
        simp only [table,cup21,Submodule.coe_smul,Prod.smul_fst,Pi.smul_apply,map_smul,
          f.smul_right,star_trivial,smul_eq_mul]
      · funext v i j
        simp only [table,cup11,res,Function.comp_apply,Submodule.coe_smul,Prod.smul_snd,
          Pi.smul_apply,map_smul,f.smul_right,star_trivial,smul_eq_mul])

theorem cycleCup_zero (z : CompactZ2 G) (x : placeCycles L N) :
    cycleCup G sim z x = 0 ↔ table G f z x ∈ B A χ N O :=
  Submodule.Quotient.mk_eq_zero ((B A χ N O).comap (Z A χ N O).subtype)

set_option maxHeartbeats 500000 in
/-- The compact-support duality map before choosing the scalar invariant. -/
def compactCup : CompactH2 G →ₗ[k] PlaceH1 L N →ₗ[k] H3 A χ N O :=
  descendFirst (placeBoundaries L N) (compactD G 0) (compactD G 1) (cycleCup G sim)
    (fun z hz x => (cycleCup_zero G sim z x).mpr (table_left G sim z hz x))
    (fun x hx z => (cycleCup_zero G sim z x).mpr (table_right G sim z x hx))

theorem compactCup_apply (z : CompactZ2 G) (x : placeCycles L N) :
    compactCup G sim (compactClass G z) ((placeBoundaries L N).mkQ x) =
      scalarClass A χ N O ⟨table G f z x,table_closed G sim z x⟩ := rfl

end Selmer.ArithDual

#print axioms Selmer.ArithDual.table_closed
#print axioms Selmer.ArithDual.table_left
#print axioms Selmer.ArithDual.table_right
#print axioms Selmer.ArithDual.compactCup
#print axioms Selmer.ArithDual.compactCup_apply
