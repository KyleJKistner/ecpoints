import Selmer.ExcisionTraceProcyclic

/-!
# The omission map on compact H³ is an isomorphism

For the strict omission of places the global group stays unchanged.
Every continuous compact cycle lifts, by taking a primitive of its
global component and restricting that primitive to the omitted places.
A cycle becoming a boundary has a local primitive at the omitted places
by unramified H² vanishing. These arguments require only field inputs
and apply over every finite-dimensional commutative coefficient algebra.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ExcisionTrace
open Filter Primitive Boundary ScalarRealization ScalarRealization.Compact ContinuousFibre
open RawFibre TraceExtension

/-- Inclusion of the old places into the intermediate set of places.
The marked primes of the old diagram are specified separately. -/
structure Retain (S T : Type*) where
  i : T ↪ S
  q₀ : T
  q₁ : T
  distinct : q₀ ≠ q₁

namespace Retain
variable {Γ S T k R : Type*} [Group Γ] [Field k] [CommRing R]
    (e : Retain S T) (A : Sites Γ S)

def old : Sites Γ T where
  D v := A.D (e.i v)
  grp v := A.grp (e.i v)
  loc v := A.loc (e.i v)
  fr v := A.fr (e.i v)
  inertia v := A.inertia (e.i v)
  q₀ := e.q₀
  q₁ := e.q₁
  distinct := e.distinct

def drop : Arrow A (e.old A) where
  φ := MonoidHom.id Γ
  j := e.i
  r v := MonoidHom.id (A.D (e.i v))
  square _ _ := rfl

variable (N : Γ → Filter Γ) (O : ∀ v, A.D v → Filter (A.D v))

def filters : ∀ v, (e.old A).D v → Filter ((e.old A).D v) :=
  fun v => O (e.i v)

theorem continuous : (e.drop A).Continuous N O N (e.filters A O) :=
  ⟨fun _ => tendsto_id,fun _ _ => tendsto_id⟩

private theorem fill {β : S → Type*} (f : ∀ v, β (e.i v)) (g : ∀ v, β v) :
    ∃ h : ∀ v, β v, (∀ v, h (e.i v) = f v) ∧ ∀ v ∉ Set.range e.i, h v = g v := by
  classical
  let h (v : S) : β v := if hv : v ∈ Set.range e.i then
    cast (congrArg β hv.choose_spec) (f hv.choose) else g v
  refine ⟨h,?_,fun v hv => dif_neg hv⟩
  intro v
  have hv : e.i v ∈ Set.range e.i := ⟨v,rfl⟩
  dsimp only [h]
  rw [dif_pos hv]
  have key (w : T) (hw : e.i w = e.i v) :
      cast (congrArg β hw) (f w) = f v := by
    have hw' := e.i.injective hw
    subst w
    rfl
  exact key hv.choose hv.choose_spec

variable {A N O} {χ : Γ →* k}
    (cont : ∀ v g, Tendsto (A.loc v) (O v g) (N (A.loc v g)))

omit [CommRing R] in
private theorem loc_mem {a : Γ → Γ → R} (ha : LC₂ N a) (v : S)
    (hc : ∀ g, Tendsto (A.loc v) (O v g) (N (A.loc v g))) :
    LC₂ (O v) (A.restrict₂ a v) := by
  intro g h
  obtain ⟨U,hU,V,hV,t⟩ := ha (A.loc v g) (A.loc v h)
  exact ⟨A.loc v ⁻¹' U,hc g hU,A.loc v ⁻¹' V,hc h hV,
    fun x hx y hy => t (A.loc v x) hx (A.loc v y) hy⟩

include cont in
theorem lift_scalar (van : Vanishing χ N)
    {z : (e.old A).Top k} (hz : z ∈ Z (e.old A) χ N (e.filters A O)) :
    ∃ y ∈ Z A χ N O, (e.drop A).top k y = z := by
  obtain ⟨a,ha,ea⟩ := van z.1 hz.1 hz.2.2.1
  obtain ⟨w,old,new⟩ := e.fill (β := fun v => A.D v → A.D v → k)
    z.2 (A.restrict₂ a)
  refine ⟨(z.1,w),⟨hz.1,?_,hz.2.2.1,?_⟩,Prod.ext rfl (funext old)⟩
  · intro v
    change LC₂ (O v) (w v)
    by_cases h : v ∈ Set.range e.i
    · obtain ⟨u,rfl⟩ := h
      rw [old]
      exact hz.2.1 u
    · rw [new v h]
      exact loc_mem ha v (cont v)
  · intro v g h i
    change d₂ _ (w v) g h i = z.1 _ _ _
    by_cases h' : v ∈ Set.range e.i
    · obtain ⟨u,rfl⟩ := h'
      rw [old]
      exact hz.2.2.2 u g h i
    · rw [new v h',← ea]
      simp only [d₂,Sites.restrict₂,map_mul,MonoidHom.comp_apply]

variable (L : ∀ v, Conditions (χ.comp (A.loc v)) (O v))

include cont in
theorem reflect_scalar (extra : ∀ v ∉ Set.range e.i, Subsingleton (L v).H2)
    {z : A.Top k} (hz : z ∈ Z A χ N O)
    (hb : (e.drop A).top k z ∈ B (e.old A) χ N (e.filters A O)) :
    z ∈ B A χ N O := by
  obtain ⟨a,b,ha,hb,he⟩ := hb
  have ea : d₂ χ a = z.1 := congrArg Prod.fst he
  have step (v : S) : ∃ u, LC₁ (O v) u ∧
      d₁ (χ.comp (A.loc v)) u = A.restrict₂ a v - z.2 v := by
    by_cases h : v ∈ Set.range e.i
    · obtain ⟨u,rfl⟩ := h
      refine ⟨b u,hb u,?_⟩
      have eq : A.restrict₂ a (e.i u) - d₁ (χ.comp (A.loc (e.i u))) (b u) =
          z.2 (e.i u) := congrFun (congrArg Prod.snd he) u
      rw [← eq,sub_sub_cancel]
    · have hw : A.restrict₂ a v - z.2 v ∈ cycles (χ.comp (A.loc v)) (O v) := by
        refine mem_cycles.mpr ⟨(c2 k k (O v)).sub_mem (loc_mem ha v (cont v)) (hz.2.1 v),?_⟩
        change boundary₂ _ _ = _
        rw [map_sub,sub_eq_zero]
        funext g l i
        change d₂ _ _ g l i = d₂ _ _ g l i
        rw [hz.2.2.2,← ea]
        simp only [d₂,Sites.restrict₂,map_mul,MonoidHom.comp_apply]
      exact ((L v).cls_zero ⟨_,hw⟩).mp ((extra v h).elim _ _)
  choose u hu eu using step
  refine ⟨a,u,ha,hu,Prod.ext ea ?_⟩
  funext v
  change A.restrict₂ a v - d₁ (χ.comp (A.loc v)) (u v) = _
  rw [eu,sub_sub_cancel]

section Algebra
variable [Algebra k R]

private theorem read_mul (p : R →ₗ[k] k) (x : k) (a : R) :
    p (algebraMap k R x * a) = x * p a := by
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]

private theorem read_boundary (p : R →ₗ[k] k) {z : A.Top R}
    (hz : z ∈ B A (twist R χ) N O) : change A p z ∈ B A χ N O := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hz
  refine ⟨fun g h => p (a g h),fun v g => p (b v g),?_,?_,?_⟩
  · intro g h
    obtain ⟨U,hU,V,hV,t⟩ := ha g h
    exact ⟨U,hU,V,hV,fun x hx y hy => congrArg p (t x hx y hy)⟩
  · exact fun v g => (hb v g).mono fun _ e => congrArg p e
  · apply Prod.ext
    · funext g h i
      simp only [change,cob,Bar.s2,d₂,Compact.twist,MonoidHom.comp_apply,RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_coe,map_sub,map_add,read_mul]
    · funext v g h
      simp only [change,cob,Bar.s1,Sites.restrict₂,Pi.sub_apply,Compact.twist,MonoidHom.comp_apply,
        RingHom.toMonoidHom_eq_coe,MonoidHom.coe_coe,map_sub,map_add,read_mul]

variable [FiniteDimensional k R]

include cont in
theorem reflect (extra : ∀ v ∉ Set.range e.i, Subsingleton (L v).H2)
    {z : A.Top R} (hz : z ∈ Z A (twist R χ) N O)
    (hb : (e.drop A).top R z ∈ B (e.old A) (twist R χ) N (e.filters A O)) :
    z ∈ B A (twist R χ) N O := by
  rw [decompose (k := k) z]
  apply (B A (twist R χ) N O).sum_mem
  intro i _
  apply (B A (twist R χ) N O).smul_mem
  exact extend_boundary (e.reflect_scalar cont L extra (read_closed _ hz)
    (read_boundary ((Module.finBasis k R).coord i) hb))

private theorem sum_scalars {X Y I : Type*} [Fintype I]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (f : X →ₗ[R] Y) (c : I → R) (x : I → X) :
    f (∑ i, c i • x i) = ∑ i, c i • f (x i) := by
  simp only [map_sum,map_smul]

include cont in
theorem lift (van : Vanishing χ N)
    {z : (e.old A).Top R} (hz : z ∈ Z (e.old A) (twist R χ) N (e.filters A O)) :
    ∃ y ∈ Z A (twist R χ) N O, (e.drop A).top R y = z := by
  let F := Module.finBasis k R
  choose y hy ey using fun i => e.lift_scalar cont van (read_closed (F.coord i) hz)
  refine ⟨∑ i, F i • change A (algebraMap k R) (y i),
    (Z A (twist R χ) N O).sum_mem fun i _ => (Z A (twist R χ) N O).smul_mem _
      (extend_closed (hy i)),?_⟩
  refine Eq.trans (sum_scalars ((e.drop A).top R) (fun i => F i)
    (fun i => change A (algebraMap k R) (y i))) ?_
  rw [decompose (k := k) z]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun x => F i • change (e.old A) (algebraMap k R) x) (ey i)

variable (R : Type*) [CommRing R] [Algebra k R] [FiniteDimensional k R]

def induced (e : Retain S T) (A : Sites Γ S) (N : Γ → Filter Γ)
    (O : ∀ v, A.D v → Filter (A.D v)) (ξ : Γ →* R) :
    H3 A ξ N O →ₗ[R] H3 (e.old A) ξ N (e.filters A O) :=
  (e.drop A).classMap (e.continuous A N O) ξ

include cont in
theorem bijective (van : Vanishing χ N)
    (extra : ∀ v ∉ Set.range e.i, Subsingleton (L v).H2) :
    Function.Bijective (induced R e A N O (twist R χ)) := by
  constructor
  · intro x y eq
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    apply (Submodule.Quotient.eq _).mpr
    change a.val - b.val ∈ B A (twist R χ) N O
    apply e.reflect cont L extra ((Z A (twist R χ) N O).sub_mem a.property b.property)
    let f := (e.drop A).cycleMap (e.continuous A N O) (twist R χ)
    change Submodule.Quotient.mk (f a) =
      (Submodule.Quotient.mk (f b) : H3 (e.old A) (twist R χ) N (e.filters A O)) at eq
    exact (Submodule.Quotient.eq _).mp eq
  · intro x
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y,hy,ey⟩ := e.lift cont van a.property
    refine ⟨Submodule.Quotient.mk ⟨y,hy⟩,?_⟩
    let b : Z (e.old A) (twist R χ) N (e.filters A O) :=
      (e.drop A).cycleMap (e.continuous A N O) (twist R χ) ⟨y,hy⟩
    have eb : b = a := Subtype.ext ey
    exact congrArg Submodule.Quotient.mk eb

/-- The omitted unramified components contribute no kernel on H³.
The equivalence is induced by the actual projection of cochains. -/
def forget (van : Vanishing χ N)
    (extra : ∀ v ∉ Set.range e.i, Subsingleton (L v).H2) :
    H3 A (twist R χ) N O ≃ₗ[R] H3 (e.old A) (twist R χ) N (e.filters A O) :=
  LinearEquiv.ofBijective _ (e.bijective cont L R van extra)

theorem forget_class (van : Vanishing χ N)
    (extra : ∀ v ∉ Set.range e.i, Subsingleton (L v).H2)
    (z : Z A (twist R χ) N O) :
    e.forget cont L R van extra (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ((e.drop A).cycleMap (e.continuous A N O) (twist R χ) z) := rfl

def unramified [Finite k] (van : Vanishing χ N)
    (extra : ∀ v ∉ Set.range e.i, Procyclic (O v)) :
    H3 A (twist R χ) N O ≃ₗ[R] H3 (e.old A) (twist R χ) N (e.filters A O) :=
  e.forget cont L R van (fun v hv => (extra v hv).finite (L v))

end Algebra

#print axioms lift_scalar
#print axioms reflect_scalar
#print axioms lift
#print axioms reflect
#print axioms bijective
#print axioms forget_class
#print axioms unramified

end Retain
end Selmer.ExcisionTrace
