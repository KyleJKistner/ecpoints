import MRField.Release.Selmer.RowsAdjoint
import MRField.Release.Selmer.ScalarRealization

/-!
# Placewise form of the numerical criterion and local duality

Both ordinary local cohomology and the image of positive cocycles
are products of the corresponding spaces for individual places.
A dimension computation and a Tate nondegeneracy test at each place
therefore suffice.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ResidualRows
open Filter Primitive Bar Boundary ContinuousFibre

variable {k V Γ S : Type*} [Field k] [AddCommGroup V] [Module k V] [Group Γ]

section Single
variable (L : Γ →* Module.End k V) (N : Γ → Filter Γ)

def placeCycles : Submodule k (Γ → V) where
  carrier := {x | LC₁ N x ∧ d1 L x = 0}
  zero_mem' := ⟨(c1 k V N).zero_mem,by funext g h; simp [d1]⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨(c1 k V N).add_mem ha.1 hb.1,?_⟩
    have e : d1 L (a+b) = d1 L a + d1 L b := by
      funext g h
      simp only [d1,Pi.add_apply,map_add]
      abel
    rw [e,ha.2,hb.2,add_zero]
  smul_mem' := by
    intro r a ha
    refine ⟨(c1 k V N).smul_mem r ha.1,?_⟩
    have e : d1 L (r • a) = r • d1 L a := by
      funext g h
      simp only [d1,Pi.smul_apply,map_smul,smul_sub,smul_add]
    rw [e,ha.2,smul_zero]

def placeBoundaries : Submodule k (placeCycles L N) where
  carrier := {x | ∃ w, x.val = d0 L w}
  zero_mem' := ⟨0,by funext g; simp [d0]⟩
  add_mem' := by
    rintro x y ⟨w,hw⟩ ⟨z,hz⟩
    refine ⟨w+z,?_⟩
    rw [Submodule.coe_add,hw,hz]
    funext g
    simp only [d0,Pi.add_apply,map_add]
    abel
  smul_mem' := by
    rintro r x ⟨w,hw⟩
    refine ⟨r • w,?_⟩
    rw [Submodule.coe_smul_of_tower,hw]
    funext g
    simp only [d0,Pi.smul_apply,map_smul,smul_sub]

abbrev PlaceH1 := (placeCycles L N) ⧸ placeBoundaries L N

def placeImage (U : Submodule k (Γ → V)) : Submodule k (PlaceH1 L N) :=
  (U.comap (placeCycles L N).subtype).map (placeBoundaries L N).mkQ

end Single

variable (A : Sites Γ S) (L : Γ →* Module.End k V) (M : ∀ v, A.D v → Filter (A.D v))

abbrev HAt (v : S) := PlaceH1 (L.comp (A.loc v)) (M v)

def collect : localCycles A L M →ₗ[k] (∀ v, HAt A L M v) where
  toFun x v := (placeBoundaries (L.comp (A.loc v)) (M v)).mkQ
    ⟨x.val v,x.property.1 v,congrFun x.property.2 v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def toPlace (v : S) : LocalH1 A L M →ₗ[k] HAt A L M v :=
  let X := placeBoundaries (L.comp (A.loc v)) (M v)
  let ev : localCycles A L M →ₗ[k] HAt A L M v :=
    { toFun := fun x => collect A L M x v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (localBoundaries A L M).liftQ ev (by
    rintro x ⟨w,e⟩
    let y : placeCycles (L.comp (A.loc v)) (M v) :=
      ⟨x.val v,x.property.1 v,congrFun x.property.2 v⟩
    change X.mkQ y = 0
    exact (Submodule.Quotient.mk_eq_zero X).mpr ⟨w v,congrFun e v⟩)

def localToPlaces : LocalH1 A L M →ₗ[k] (∀ v, HAt A L M v) where
  toFun x v := toPlace A L M v x
  map_add' x y := funext fun v => map_add (toPlace A L M v) x y
  map_smul' a x := funext fun v => map_smul (toPlace A L M v) a x

theorem collect_surjective (z : ∀ v, HAt A L M v) :
    ∃ x, collect A L M x = z := by
  choose x hx using fun v => (placeBoundaries (L.comp (A.loc v)) (M v)).mkQ_surjective (z v)
  exact ⟨⟨fun v => (x v).val,fun v => (x v).property.1,
    funext fun v => (x v).property.2⟩,funext hx⟩

def localEquiv : LocalH1 A L M ≃ₗ[k] (∀ v, HAt A L M v) :=
  LinearEquiv.ofBijective (localToPlaces A L M) (by
    constructor
    · intro z u hz
      obtain ⟨x,rfl⟩ := (localBoundaries A L M).mkQ_surjective z
      obtain ⟨y,rfl⟩ := (localBoundaries A L M).mkQ_surjective u
      have h (v : S) : ∃ w, x.val v - y.val v = d0 (L.comp (A.loc v)) w := by
        let ev (t : localCycles A L M) : placeCycles (L.comp (A.loc v)) (M v) :=
          ⟨t.val v,t.property.1 v,congrFun t.property.2 v⟩
        let B := placeBoundaries (L.comp (A.loc v)) (M v)
        have hy : B.mkQ (ev x) = B.mkQ (ev y) := congrFun hz v
        exact (Submodule.Quotient.eq B).mp hy
      choose w hw using h
      exact (localClass_eq A L M x y).mpr ⟨w,funext hw⟩
    · intro z
      obtain ⟨x,e⟩ := collect_surjective A L M z
      exact ⟨localClass A L M x,e⟩)

variable {A L M} {N : Γ → Filter Γ} (G : Diagram A L N M)
abbrev positiveAt (v : S) : Submodule k (HAt A L M v) :=
  placeImage (L.comp (A.loc v)) (M v) (G.pos v).u1

theorem positive_mem (x : positiveImage A L M (plus G)) (v : S) :
    localEquiv A L M x.val v ∈ positiveAt G v := by
  obtain ⟨y,hy,e⟩ := (mem_positiveImage _ _ _ _ _).mp x.property
  rw [← e]
  exact ⟨⟨y.val v,y.property.1 v,congrFun y.property.2 v⟩,(mem_plus G _).mp hy v,rfl⟩

def positiveMap :
    positiveImage A L M (plus G) →ₗ[k] (∀ v, ↥(positiveAt G v)) where
  toFun x v := ⟨localEquiv A L M x.val v,positive_mem G x v⟩
  map_add' x y := funext fun v => Subtype.ext (congrFun (map_add (localEquiv A L M) x.val y.val) v)
  map_smul' r x := funext fun v => Subtype.ext (congrFun (map_smul (localEquiv A L M) r x.val) v)

def positiveEquiv :
    positiveImage A L M (plus G) ≃ₗ[k] (∀ v, ↥(positiveAt G v)) :=
  LinearEquiv.ofBijective (positiveMap G) (by
    constructor
    · intro x y h
      exact Subtype.ext ((localEquiv A L M).injective
        (funext fun v => congrArg Subtype.val (congrFun h v)))
    · intro z
      have h (v : S) : ∃ x : placeCycles (L.comp (A.loc v)) (M v),
          x.val ∈ (G.pos v).u1 ∧ (placeBoundaries (L.comp (A.loc v)) (M v)).mkQ x = (z v).val :=
        (z v).property
      choose x hx ex using h
      let y : localCycles A L M := ⟨fun v => (x v).val,fun v => (x v).property.1,
        funext fun v => (x v).property.2⟩
      have hy : y.val ∈ plus G := (mem_plus G _).mpr hx
      exact ⟨⟨localClass A L M y,⟨y,hy,rfl⟩⟩,funext fun v => Subtype.ext (ex v)⟩)

variable [Fintype S] [∀ v, FiniteDimensional k (HAt A L M v)]

theorem finite_of_places (A : Sites Γ S) (L : Γ →* Module.End k V)
    (M : ∀ v, A.D v → Filter (A.D v)) [∀ v, FiniteDimensional k (HAt A L M v)] :
    FiniteDimensional k (LocalH1 A L M) :=
  Module.Finite.equiv (localEquiv A L M).symm

theorem dimension_of_places
    (dim : ∀ v, Module.finrank k (HAt A L M v) ≤ 2 * Module.finrank k (positiveAt G v)) :
    Module.finrank k (LocalH1 A L M) ≤ 2 * Module.finrank k (positiveImage A L M (plus G)) := by
  letI : ∀ v, FiniteDimensional k (positiveAt G v) := fun v => by
    exact Module.Finite.of_injective (positiveAt G v).subtype (positiveAt G v).subtype_injective
  letI : ∀ v, Module.Free k (HAt A L M v) := fun _ => by infer_instance
  letI : ∀ v, Module.Free k (positiveAt G v) := fun _ => by infer_instance
  rw [(localEquiv A L M).finrank_eq,(positiveEquiv G).finrank_eq,
    Module.finrank_pi_fintype,Module.finrank_pi_fintype,Finset.mul_sum]
  exact Finset.sum_le_sum (fun v _ => dim v)

variable [StarRing k] {χ : Γ →* k} (f : Translation.Form k V)
  (T : ScalarRealization.Data A χ N M)

/-- The ordinary local Tate nondegeneracy statement for a single place. -/
def PlaceDual (v : S) : Prop :=
  ∀ a : placeCycles (L.comp (A.loc v)) (M v),
    (∀ b : placeCycles (L.comp (A.loc v)) (M v),
      T.inv v (cup11 f (L.comp (A.loc v)) a.val b.val) = 0) →
    ∃ w, a.val = d0 (L.comp (A.loc v)) w

omit [∀ v, FiniteDimensional k (HAt A L M v)] in
theorem nondegenerate_of_places (localDual : ∀ v, PlaceDual (L := L) f T v)
    (a : AtOne A V) (ca : Cycle A L M a)
    (test : ∀ z, Cycle A L M z → tate A L f T.base a z = 0) : ∃ w, a = bd A L w := by
  classical
  have h (v : S) : ∃ w, a v = d0 (L.comp (A.loc v)) w := by
    let x : placeCycles (L.comp (A.loc v)) (M v) := ⟨a v,ca.1 v,congrFun ca.2 v⟩
    apply localDual v x
    intro y
    let z : AtOne A V := Pi.single v y.val
    have hz (u : S) : z u ∈ placeCycles (L.comp (A.loc u)) (M u) := by
      by_cases e : u = v
      · subst u
        simpa only [z,Pi.single_eq_same] using y.property
      · rw [show z u = 0 from Pi.single_eq_of_ne e _]
        exact Submodule.zero_mem _
    have cz : Cycle A L M z := ⟨fun u => (hz u).1,funext fun u => (hz u).2⟩
    have e : (fun u => cup11 f (L.comp (A.loc u)) (a u) (z u)) =
        (Pi.single v (cup11 f (L.comp (A.loc v)) x.val y.val) : A.Local k) := by
      funext u
      by_cases hu : u = v
      · subst u
        simp only [z,Pi.single_eq_same,x]
      · rw [show z u = 0 from Pi.single_eq_of_ne hu _, Pi.single_eq_of_ne hu]
        funext g j
        simp [cup11]
    have eq := test z cz
    rw [tate,e] at eq
    exact (T.base_value v _).symm.trans eq
  choose w hw using h
  exact ⟨w,funext hw⟩

variable [TrivialStar k]

include G in
theorem localDuality_of_places
    (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
    (localDual : ∀ v, PlaceDual (L := L) f T v) : LocalDuality A L M f T.base := by
  letI := finite_of_places A L M
  exact localDuality_of_nondegenerate G.action T.base_descends sim
    (nondegenerate_of_places f T localDual)

end Selmer.ResidualRows

#print axioms Selmer.ResidualRows.localEquiv
#print axioms Selmer.ResidualRows.positiveEquiv
#print axioms Selmer.ResidualRows.finite_of_places
#print axioms Selmer.ResidualRows.dimension_of_places
#print axioms Selmer.ResidualRows.nondegenerate_of_places
#print axioms Selmer.ResidualRows.localDuality_of_places
