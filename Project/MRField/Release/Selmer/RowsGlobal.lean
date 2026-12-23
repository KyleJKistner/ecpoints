import MRField.Release.Selmer.RowsClasses

/-!
# The ordinary residual Selmer group and the fibre basis

Define the ordinary Selmer group using only global continuous cocycles,
principal coboundaries and local images in continuous cohomology. A
comparison on cochains identifies a global basis with the basis needed
in the fibre. Injectivity uses precisely surjectivity on local H⁰ and
injectivity on local H¹ for the positive inclusion.
-/
set_option autoImplicit false
open Module (Basis)
noncomputable section
namespace Selmer.ResidualRows
open Filter Primitive Bar Boundary RawFibre Subcomplex ContinuousFibre

variable {k W Γ S ι : Type*} [Field k] [AddCommGroup W] [Module k W] [Group Γ]
  {L : Γ →* Module.End k W} {N : Γ → Filter Γ}

def principal (L : Γ →* Module.End k W) : W →ₗ[k] (Γ → W) where
  toFun := d0 L
  map_add' x y := by funext g; simp only [d0,map_add,Pi.add_apply]; abel
  map_smul' r x := by funext g; simp [d0,smul_sub]

/-- All local conditions concern continuous cochains. Membership in
the positive submodule supplies continuity of a, and continuity of
the action supplies it for principal coboundaries. -/
structure LocalComparison (P : Positive L N) : Prop where
  zero : ∀ x, d0 L x = 0 → x ∈ P.u0
  one : ∀ a ∈ P.u1, d1 L a = 0 → (∃ x, d0 L x = a) →
    ∃ x ∈ P.u0, d0 L x = a

namespace LocalComparison
variable {P : Positive L N}

theorem primitive (h : LocalComparison P) (x : W) (hx : d0 L x ∈ P.u1) : x ∈ P.u0 := by
  obtain ⟨u,hu,e⟩ := h.one _ hx (d1_d0 L x) ⟨x,rfl⟩
  have eq : d0 L (x - u) = 0 := by
    change principal L (x - u) = 0
    rw [map_sub,sub_eq_zero]
    exact e.symm
  exact (sub_add_cancel x u) ▸ P.u0.add_mem (h.zero _ eq) hu

theorem of_primitive (h : ∀ x, d0 L x ∈ P.u1 → x ∈ P.u0) : LocalComparison P where
  zero x hx := h x (hx.symm ▸ P.u1.zero_mem)
  one a ha _ := by
    rintro ⟨x,rfl⟩
    exact ⟨x,h x ha,rfl⟩

/-- Silent places need only the absence of local fixed vectors. -/
theorem silent (fixed : ∀ x, (∀ g, L g x = x) → x = 0) :
    LocalComparison (Positive.silent L N) := by
  apply of_primitive
  intro x hx
  change d0 L x ∈ (⊥ : Submodule k (Γ → W)) at hx
  have h := (Submodule.mem_bot _).mp hx
  exact (Submodule.mem_bot _).mpr (fixed x (fun g => sub_eq_zero.mp (congrFun h g)))

/-- Absence of invariants in the quotient by the ordinary line suffices. -/
theorem ordinary (mul : MulCont N) (act : LC₁ N L) (U : Submodule k W)
    (stable : ∀ g x, x ∈ U → L g x ∈ U)
    (fixed : ∀ x, (∀ g, L g x - x ∈ U) → x ∈ U) :
    LocalComparison (Positive.ordinary mul act U stable) := by
  apply of_primitive
  intro x hx
  exact fixed x (show d0 L x ∈ values1 U N from hx).2


/-- A short positive complex whose classes are independent modulo local
boundaries and whose degree-zero image contains all local invariants. -/
theorem short {U V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (a : U →ₗ[k] W) (b : V →ₗ[k] (Γ → W)) (δ : U →ₗ[k] V)
    (lc : ∀ y, LC₁ N (b y)) (chain : ∀ x, d0 L (a x) = b (δ x))
    (closed : ∀ y, d1 L (b y) = 0)
    (fixed : ∀ x, (∀ g, L g x = x) → ∃ u, a u = x)
    (indep : ∀ y x, d0 L x = b y → ∃ u, δ u = y) :
    LocalComparison (Positive.short a b δ lc chain closed) where
  zero x hx := fixed x (fun g => sub_eq_zero.mp (congrFun hx g))
  one _ ha _ := by
    obtain ⟨y,rfl⟩ := ha
    rintro ⟨x,hx⟩
    obtain ⟨u,rfl⟩ := indep y x hx
    exact ⟨a u,⟨u,rfl⟩,chain u⟩

end LocalComparison

variable {A : Sites Γ S} {M : ∀ v, A.D v → Filter (A.D v)}
  (G : Diagram A L N M)

/-- A local cochain lies in the positive image modulo a principal
coboundary. In applying this test to a cocycle, the positive cochain
is automatically closed. -/
def localImage (P : Positive L N) : Submodule k (Γ → W) :=
  P.u1 ⊔ LinearMap.range (principal L)

/-- The ordinary Selmer cocycles before quotienting by global
coboundaries. This definition only uses continuous global cochains
and the positive images in the local complexes. -/
def selmerCycles : Submodule k (Γ → W) where
  carrier := {x | LC₁ N x ∧ d1 L x = 0 ∧
    ∀ v, x ∘ A.loc v ∈ localImage (G.pos v)}
  zero_mem' := by
    refine ⟨(c1 k W N).zero_mem,?_,fun v => (localImage (G.pos v)).zero_mem⟩
    funext g h; simp [d1]
  add_mem' := by
    intro x y hx hy
    refine ⟨(c1 k W N).add_mem hx.1 hy.1,?_,fun v =>
      (localImage (G.pos v)).add_mem (hx.2.2 v) (hy.2.2 v)⟩
    have h : d1 L (x+y) = d1 L x + d1 L y := by
      funext g j; simp only [d1,map_add,Pi.add_apply]; abel
    rw [h,hx.2.1,hy.2.1,add_zero]
  smul_mem' := by
    intro r x hx
    refine ⟨(c1 k W N).smul_mem r hx.1,?_,fun v =>
      (localImage (G.pos v)).smul_mem r (hx.2.2 v)⟩
    have h : d1 L (r • x) = r • d1 L x := by
      funext g j; simp [d1,smul_sub,smul_add]
    rw [h,hx.2.1,smul_zero]

def globalBoundary : W →ₗ[k] selmerCycles G :=
  (principal L).codRestrict _ (fun w => ⟨d0_lc G.act w,d1_d0 L w,
    fun _ => Submodule.mem_sup_right ⟨w,rfl⟩⟩)

/-- Ordinary global Selmer H¹. -/
abbrev GlobalSelmer := (selmerCycles G) ⧸ LinearMap.range (globalBoundary G)

def classOfGlobal : selmerCycles G →ₗ[k] GlobalSelmer G :=
  (LinearMap.range (globalBoundary G)).mkQ


theorem global_exact (z : selmerCycles G) :
    classOfGlobal G z = 0 ↔ ∃ w, d0 L w = z.val := by
  change (LinearMap.range (globalBoundary G)).mkQ z = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨w,e⟩ => ⟨w,congrArg Subtype.val e⟩,
    fun ⟨w,e⟩ => ⟨w,Subtype.ext e⟩⟩

theorem local_eq {y : G.X} (hy : G.differential₁ y = 0) (v : S) :
    y.val.1 ∘ A.loc v - y.val.2.1 v =
      d0 (L.comp (A.loc v)) (y.val.2.2 v) :=
  sub_eq_zero.mp (congrArg (fun t : G.Y => t.val.2.2 v) hy)

theorem global_mem (y : G.X) (hy : G.differential₁ y = 0) :
    y.val.1 ∈ selmerCycles G := by
  obtain ⟨lc,hp⟩ := (G.mem_X _).mp y.property
  refine ⟨lc,congrArg (fun t : G.Y => t.val.1) hy,fun v => ?_⟩
  refine Submodule.mem_sup.mpr ⟨_,hp v,_,⟨y.val.2.2 v,rfl⟩,?_⟩
  exact (sub_eq_iff_eq_add'.mp (local_eq G hy v)).symm

/-- Every ordinary Selmer cocycle lifts, even when the local comparisons
are not injective. -/
theorem lift_global (z : selmerCycles G) :
    ∃ y : G.X, G.differential₁ y = 0 ∧ y.val.1 = z.val := by
  have lift (v : S) : ∃ b ∈ (G.pos v).u1, ∃ w,
      z.val ∘ A.loc v = b + d0 (L.comp (A.loc v)) w := by
    obtain ⟨b,hb,_,⟨w,rfl⟩,e⟩ := Submodule.mem_sup.mp (z.property.2.2 v)
    exact ⟨b,hb,w,e.symm⟩
  choose b hb w e using lift
  let y : G.X := ⟨(z.val,b,w),(G.mem_X _).mpr ⟨z.property.1,hb⟩⟩
  refine ⟨y,Subtype.ext (Prod.ext z.property.2.1 (Prod.ext ?_ ?_)),rfl⟩
  · funext v
    change d1 (L.comp (A.loc v)) (b v) = 0
    have H := upper_diff A L y.val
    have H₀ : (diff A L y.val).2.2 v = 0 := sub_eq_zero.mpr (sub_eq_iff_eq_add'.mpr (e v))
    have H₁ := (closed A L H).2 v
    change d1 _ _ = (fun g h => d1 L z.val (A.loc v g) (A.loc v h)) -
      d1 (L.comp (A.loc v)) (b v) at H₁
    rw [H₀,z.property.2.1] at H₁
    have zero : d1 (L.comp (A.loc v)) 0 = 0 := by funext g h; simp [d1]
    rw [zero] at H₁
    exact (sub_eq_zero.mp H₁.symm).symm
  · exact funext fun v => sub_eq_zero.mpr (sub_eq_iff_eq_add'.mpr (e v))


variable (compare : ∀ v, LocalComparison (G.pos v))

include compare in
/-- If the global part of a closed fibre element is principal then
the correction cochain determines an admissible positive primitive.
No choice of a local primitive survives in H¹. -/
theorem lift_principal (y : G.X) (hy : G.differential₁ y = 0) (w : W)
    (e : d0 L w = y.val.1) : ∃ z : G.B, G.differential₀ z = y := by
  let u : S → W := fun v => w - y.val.2.2 v
  have du (v : S) : d0 (L.comp (A.loc v)) (u v) = y.val.2.1 v := by
    change principal (L.comp (A.loc v)) (w - y.val.2.2 v) = _
    rw [map_sub]
    change d0 L w ∘ A.loc v - d0 (L.comp (A.loc v)) (y.val.2.2 v) = _
    rw [e,← local_eq G hy v,sub_sub_cancel]
  have hu (v : S) : u v ∈ (G.pos v).u0 := by
    apply (compare v).primitive
    rw [du]
    exact ((G.mem_X _).mp y.property).2 v
  refine ⟨⟨(w,u),(G.mem_B _).mpr hu⟩,
    Subtype.ext (Prod.ext e (Prod.ext (funext du) ?_))⟩
  exact funext fun v => sub_sub_cancel w (y.val.2.2 v)

/-- Actual global basis test. Only the global cochains and their ordinary
cohomology classes are present here. No positive representatives or
fibre corrections are specified. -/
def GlobalBasis (g : (ι → k) → Γ → W) : Prop :=
  ∃ e : (ι → k) ≃ₗ[k] GlobalSelmer G, ∀ a, ∃ z : selmerCycles G,
    z.val = g a ∧ classOfGlobal G z = e a

variable (b : (ι → k) →ₗ[k] G.X)
  (hb : ∀ a, G.differential₁ (b a) = 0)
  (basis : GlobalBasis G (fun a => (b a).val.1))

include basis in
theorem global_independent (a : ι → k) (w : W) (h : d0 L w = (b a).val.1) : a = 0 := by
  obtain ⟨e,he⟩ := basis
  obtain ⟨z,hz,hc⟩ := he a
  apply e.injective
  rw [map_zero,← hc,global_exact,hz]
  exact ⟨w,h⟩

include compare hb basis in
theorem basis_of_global : BasisTest G b where
  indep a z h :=
    global_independent G b basis a z.val.1 (congrArg (fun t : G.X => t.val.1) h.symm)
  span y hy := by
    obtain ⟨e,he⟩ := basis
    let t : selmerCycles G := ⟨_,global_mem G y hy⟩
    obtain ⟨a,ha⟩ := e.surjective (classOfGlobal G t)
    obtain ⟨z,hz,hc⟩ := he a
    have eq : classOfGlobal G (t-z) = 0 := by rw [map_sub,hc,ha,sub_self]
    obtain ⟨u,hu⟩ := (global_exact G _).mp eq
    change d0 L u = y.val.1 - z.val at hu
    rw [hz] at hu
    have d : G.differential₁ (y-b a) = 0 := by rw [map_sub,hy,hb,sub_zero]
    obtain ⟨w,hw⟩ := lift_principal G compare _ d u hu
    exact ⟨w,a,(sub_eq_iff_eq_add.mp hw.symm)⟩


/-- The given family represents an ordinary global Selmer basis.
The representatives can be checked separately, one column at a time. -/
def GlobalColumns (x : ι → Γ → W) : Prop :=
  ∃ e : Basis ι k (GlobalSelmer G), ∀ i, ∃ z : selmerCycles G,
    z.val = x i ∧ classOfGlobal G z = e i

variable [Fintype ι] [DecidableEq ι]

include hb in
theorem global_of_columns (given : GlobalColumns G (fun i => (b (Pi.single i 1)).val.1)) :
    GlobalBasis G (fun a => (b a).val.1) := by
  obtain ⟨e,he⟩ := given
  let u : (ι → k) →ₗ[k] selmerCycles G :=
    { toFun := fun a => ⟨_,global_mem G _ (hb a)⟩
      map_add' := fun a b' => Subtype.ext
        (congrArg (fun x : G.X => x.val.1) (map_add b a b'))
      map_smul' := fun r a => Subtype.ext
        (congrArg (fun x : G.X => x.val.1) (map_smul b r a)) }
  have eq : (classOfGlobal G).comp u = e.equivFun.symm.toLinearMap := by
    apply (Pi.basisFun k ι).ext
    intro i
    obtain ⟨z,hz,hc⟩ := he i
    have eu : u (Pi.single i 1) = z := Subtype.ext hz.symm
    rw [Pi.basisFun_apply,LinearMap.comp_apply,eu,hc,LinearEquiv.coe_coe,
      Basis.equivFun_symm_apply]
    simp [Pi.single_apply,ite_smul]
  exact ⟨e.equivFun.symm,fun a => ⟨u a,rfl,LinearMap.congr_fun eq a⟩⟩

include compare hb in
theorem basis_of_columns (given : GlobalColumns G (fun i => (b (Pi.single i 1)).val.1)) :
    BasisTest G b ∧ (∀ a w, d0 L w = (b a).val.1 → a = 0) := by
  have h := global_of_columns G b hb given
  exact ⟨basis_of_global G compare b hb h,global_independent G b h⟩


end Selmer.ResidualRows

#print axioms Selmer.ResidualRows.lift_global
#print axioms Selmer.ResidualRows.lift_principal
#print axioms Selmer.ResidualRows.global_independent
#print axioms Selmer.ResidualRows.basis_of_global
#print axioms Selmer.ResidualRows.basis_of_columns
