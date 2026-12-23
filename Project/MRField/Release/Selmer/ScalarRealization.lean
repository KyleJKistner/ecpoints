import MRField.Release.Selmer.Subcomplex
import MRField.Release.Selmer.TraceExtension
import MRField.Release.Selmer.CochainLift

/-!
# Constructing a normalized compact trace

Fix scalar coefficients in a field k, local invariants on continuous
two-cocycles killing boundaries, and reciprocity on the restrictions
of continuous global two-cocycles. No compact trace or compact-support
cohomology is given.

An extension of the local functionals to all tables defines a sum on
restrictions of continuous global two-cochains. Reciprocity makes this
sum factor through the global differential. Subtract an extension of
the resulting functional on three-cochains from the sum on local
tables. The result kills every admissible compact boundary and takes
the normalized value on every local cycle.

The same construction extends to finite-dimensional coefficient
algebras, preserving the boundary identity, the normalized local
values, and reduction to the old trace on arbitrary tables.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ScalarRealization
open Boundary Primitive Filter RawFibre TraceExtension DualNumber TrivSqZeroExt
open scoped Selmer.Pairing

variable {Γ S k : Type*} [Group Γ] [Field k]

/-- Continuous two-cochains with discrete values. -/
def pairs (k : Type*) [Field k] (N : Γ → Filter Γ) :
    Submodule k (Γ → Γ → k) where
  carrier := {a | LC₂ N a}
  zero_mem' _ _ := ⟨Set.univ, univ_mem, Set.univ, univ_mem, fun _ _ _ _ => rfl⟩
  add_mem' := by
    intro a b ha hb g h
    obtain ⟨U,hU,V,hV,huv⟩ := ha g h
    obtain ⟨P,hP,Q,hQ,hpq⟩ := hb g h
    refine ⟨U ∩ P, inter_mem hU hP, V ∩ Q, inter_mem hV hQ, ?_⟩
    intro x hx y hy
    exact congrArg₂ (· + ·) (huv x hx.1 y hy.1) (hpq x hx.2 y hy.2)
  smul_mem' := by
    intro r a ha g h
    obtain ⟨U,hU,V,hV,huv⟩ := ha g h
    exact ⟨U,hU,V,hV,fun x hx y hy => congrArg (r • ·) (huv x hx y hy)⟩

def boundary₂ (χ : Γ →* k) : (Γ → Γ → k) →ₗ[k] (Γ → Γ → Γ → k) where
  toFun := d₂ χ
  map_add' a b := by
    funext g h i
    simp only [d₂, Pi.add_apply, mul_add]
    abel
  map_smul' r a := by
    funext g h i
    simp only [d₂, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, mul_add]
    rw [mul_left_comm]

/-- Continuous scalar two-cocycles. -/
def cycles (χ : Γ →* k) (N : Γ → Filter Γ) :=
  pairs k N ⊓ LinearMap.ker (boundary₂ χ)

theorem mem_cycles {χ : Γ →* k} {N : Γ → Filter Γ} {a : Γ → Γ → k} :
    a ∈ cycles χ N ↔ LC₂ N a ∧ d₂ χ a = 0 := Iff.rfl

/-- Factor a functional through a linear map, then extend it to the
whole codomain. Only the field case is needed. -/
private theorem factor {U V : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] (d : U →ₗ[k] V) (r : U →ₗ[k] k)
    (h : ∀ x, d x = 0 → r x = 0) : ∃ t : V →ₗ[k] k, ∀ x, t (d x) = r x := by
  obtain ⟨s,hs⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨t,ht⟩ := (r.comp s).exists_extend
  refine ⟨t,fun x => ?_⟩
  change (t ∘ₗ (LinearMap.range d).subtype) (d.rangeRestrict x) = _
  rw [ht, LinearMap.comp_apply]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply h
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (d.rangeRestrict x))

/-- Only local invariants and ordinary scalar reciprocity are required.
The values away from local cycles are auxiliary, chosen by ofLocal. -/
structure Data (A : Sites Γ S) (χ : Γ →* k)
    (N : Γ → Filter Γ) (O : ∀ v, A.D v → Filter (A.D v)) [Fintype S] where
  inv : ∀ v, (A.D v → A.D v → k) →ₗ[k] k
  boundary : ∀ v b, LC₁ (O v) b → inv v (Bar.s1 (χ.comp (A.loc v)) b) = 0
  reciprocity : ∀ a, LC₂ N a → d₂ χ a = 0 → ∑ v, inv v (A.restrict₂ a v) = 0

namespace Data
variable {A : Sites Γ S} {χ : Γ →* k} {N : Γ → Filter Γ}
    {O : ∀ v, A.D v → Filter (A.D v)} [Fintype S] (T : Data A χ N O)

/-- Sum on the restrictions of continuous global two-cochains. -/
def restricted : pairs k N →ₗ[k] k where
  toFun a := ∑ v, T.inv v (A.restrict₂ a.val v)
  map_add' a b := by
    have e (v : S) : A.restrict₂ (a+b).val v =
        A.restrict₂ a.val v + A.restrict₂ b.val v := rfl
    simp only [e,map_add,Finset.sum_add_distrib]
  map_smul' r a := by
    have e (v : S) : A.restrict₂ (r • a).val v = r • A.restrict₂ a.val v := rfl
    simp only [e,map_smul, Finset.smul_sum,RingHom.id_apply]

theorem correction_exists :
    ∃ t : (Γ → Γ → Γ → k) →ₗ[k] k, ∀ a, LC₂ N a →
      t (d₂ χ a) = ∑ v, T.inv v (A.restrict₂ a v) := by
  obtain ⟨t,ht⟩ := factor ((boundary₂ χ).comp (pairs k N).subtype) T.restricted
    (fun a h => T.reciprocity a.val a.property h)
  exact ⟨t,fun a ha => ht ⟨a,ha⟩⟩

def correction : (Γ → Γ → Γ → k) →ₗ[k] k := T.correction_exists.choose

def base : A.Top k →ₗ[k] k where
  toFun z := (∑ v, T.inv v (z.2 v)) - T.correction z.1
  map_add' a b := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,Finset.sum_add_distrib]
    abel
  map_smul' r a := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,Finset.smul_sum,
      RingHom.id_apply,smul_sub]

theorem base_descends : Subcomplex.Descends A χ T.base N O := by
  intro a b ha hb
  change (∑ v, T.inv v (A.restrict₂ a v - Bar.s1 (χ.comp (A.loc v)) (b v))) -
    T.correction (d₂ χ a) = 0
  rw [correction, T.correction_exists.choose_spec a ha]
  simp only [map_sub, T.boundary _ _ (hb _), sub_zero, sub_self]

theorem base_local (z : A.Local k) :
    T.base (0,z) = ∑ v, T.inv v (z v) := by
  simp [base]

theorem base_value [DecidableEq S] (v : S) (b : A.D v → A.D v → k) :
    T.base (A.atPlace v b) = T.inv v b := by
  rw [Sites.atPlace, T.base_local, Finset.sum_eq_single v]
  · simp
  · intro w _ h
    simp [h]
  · simp


/-- Pack the global three-cochain and the family of local two-cochains
into a single function before changing scalars. -/
def packed : (Index A → k) →ₗ[k] k :=
  T.base.comp (pack A k).symm.toLinearMap

section Algebra
variable (R : Type*) [CommRing R] [Algebra k R] [FiniteDimensional k R]

def trace : A.Top R →ₗ[R] R := (coeff R T.packed).comp (pack A R).toLinearMap

private theorem vec_self {X : Type*} (t : (X → k) →ₗ[k] k) (z : X → k) :
    vec t k z = t z := by
  have he : simple z (1 : k) = z := by funext x; simp [simple]
  simpa only [he, smul_eq_mul, mul_one] using vec_simple t z (1 : k)

theorem read (u : R →ₗ[k] k) (z : A.Top R) :
    u (T.trace R z) = T.base (change A u z) := by
  change u (vec T.packed R (pack A R z)) = _
  rw [← natural, vec_self, ← change_pack, packed, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

theorem read_local (u : R →ₗ[k] k) (z : A.Local R) :
    u (T.trace R (0,z)) = ∑ v, T.inv v (fun g h => u (z v g h)) := by
  rw [T.read]
  have he : change A u (0,z) = (0, fun v g h => u (z v g h)) := by
    apply Prod.ext
    · funext g h i
      exact map_zero u
    · rfl
  rw [he,T.base_local]

theorem read_place [DecidableEq S] (u : R →ₗ[k] k) (v : S)
    (b : A.D v → A.D v → R) :
    u (T.trace R (A.atPlace v b)) = T.inv v (fun g h => u (b g h)) := by
  rw [Sites.atPlace,T.read_local,Finset.sum_eq_single v]
  · simp
  · intro w _ h
    have he : (fun g l => u ((Pi.single v b : A.Local R) w g l)) = 0 := by
      funext g l
      simp [h]
    rw [he, map_zero]
  · simp

private theorem separate {x y : R} (h : ∀ u : R →ₗ[k] k, u x = u y) : x = y := by
  apply (Module.finBasis k R).repr.injective
  ext i
  exact h ((Module.finBasis k R).coord i)

/-- Simultaneous change of all coefficient entries, allowing any
constant scalar factor multiplying a field-valued cochain. -/
theorem constant (a : R) (z : A.Top k) :
    T.trace R (change A (fun b => b • a) z) = T.base z • a := by
  change coeff R T.packed (pack A R _) = _
  rw [change_pack]
  change coeff R T.packed (simple (pack A k z) a) = _
  rw [coeff_simple, packed, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

theorem value [DecidableEq S] (v : S) (b : A.D v → A.D v → k) :
    T.trace R (A.atPlace v (fun g h => algebraMap k R (b g h))) =
      algebraMap k R (T.inv v b) := by
  have he : change A (fun x : k => x • (1 : R)) (A.atPlace v b) =
      A.atPlace v (fun g h => algebraMap k R (b g h)) := by
    apply Prod.ext
    · funext g h l
      simp [change,Sites.atPlace]
    · funext w g l
      by_cases hw : w = v
      · subst w
        simp [change,Sites.atPlace,Algebra.smul_def]
      · simp [change,Sites.atPlace,hw]
  rw [← he,T.constant,T.base_value,Algebra.smul_def,mul_one]

omit [FiniteDimensional k R] in
private theorem functional_mul (u : R →ₗ[k] k) (x : k) (a : R) :
    u (algebraMap k R x * a) = x * u a := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

omit [Fintype S] [FiniteDimensional k R] in
private theorem cob_read (u : R →ₗ[k] k) (a : Γ → Γ → R)
    (b : ∀ v, A.D v → R) :
    change A u (cob A ((algebraMap k R).toMonoidHom.comp χ) a b) =
      cob A χ (fun g h => u (a g h)) (fun v g => u (b v g)) := by
  apply Prod.ext
  · funext g h i
    simp only [change, cob, Bar.s2, d₂, MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_coe, map_sub, map_add, functional_mul]
  · funext v g h
    simp only [change, cob, Bar.s1, Sites.restrict₂, Pi.sub_apply, MonoidHom.comp_apply,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_sub, map_add, functional_mul]

/-- All compact boundaries formed from continuous cochains vanish. -/
theorem descends : Subcomplex.Descends A ((algebraMap k R).toMonoidHom.comp χ)
    (T.trace R) N O := by
  intro a b ha hb
  apply separate (k := k) R
  intro u
  rw [map_zero,T.read,cob_read]
  apply T.base_descends
  · intro g h
    obtain ⟨U,hU,V,hV,huv⟩ := ha g h
    exact ⟨U,hU,V,hV,fun x hx y hy => congrArg u (huv x hx y hy)⟩
  · exact fun v g => (hb v g).mono fun _ e => congrArg u e

/-- Any homomorphism of finite-dimensional coefficient algebras. -/
theorem naturality {B : Type*} [CommRing B] [Algebra k B] [FiniteDimensional k B]
    (f : R →ₐ[k] B) (z : A.Top R) :
    T.trace B (change A f z) = f (T.trace R z) := by
  change coeff B T.packed (pack A B _) = _
  rw [change_pack, coeff_change]
  rfl


def dual : A.Top R[ε] →ₗ[R[ε]] R[ε] := dualTop A (T.trace R)

attribute [local instance] TraceExtension.dual_finite

theorem dual_eq (z : A.Top R[ε]) : T.dual R z = T.trace R[ε] z :=
  (coeff_dual A T.packed z).symm

theorem dual_descends :
    Subcomplex.Descends A (TraceExtension.chi ((algebraMap k R).toMonoidHom.comp χ))
      (T.dual R) N O := by
  intro a b ha hb
  have hg (u : R[ε] → R) : LC₂ N (fun g h => u (a g h)) := by
    intro g h
    obtain ⟨U,hU,V,hV,huv⟩ := ha g h
    exact ⟨U,hU,V,hV,fun x hx y hy => congrArg u (huv x hx y hy)⟩
  have hl (u : R[ε] → R) (v : S) : LC₁ (O v) (fun g => u (b v g)) :=
    fun g => (hb v g).mono fun _ e => congrArg u e
  exact dualTop_boundary A _ _ a b (T.descends R _ _ (hg fst) (hl fst))
    (T.descends R _ _ (hg snd) (hl snd))

theorem dual_constant (z : A.Top R) : T.dual R (change A inl z) = inl (T.trace R z) :=
  dualTop_constant A _ _

variable {G : Type*} [Group G] {B : Sites G S} (s : CochainLift.Square A B)

/-- Reduction is pullback followed by the old trace even on noncycles. -/
theorem reduced (z : B.Top R) :
    s.reduced (T.dual R) z = T.trace R
      (fun g h l => z.1 (s.π g) (s.π h) (s.π l),
       fun v g h => z.2 v (s.r v g) (s.r v h)) := rfl

theorem reduced_place [DecidableEq S] (v : S) (b : B.D v → B.D v → R) :
    s.reduced (T.dual R) (B.atPlace v b) =
      T.trace R (A.atPlace v (fun g h => b (s.r v g) (s.r v h))) := by
  rw [T.reduced]
  apply congrArg (T.trace R)
  apply Prod.ext
  · rfl
  · funext w g h
    by_cases hw : w = v
    · subst w
      simp [Sites.atPlace]
    · simp [Sites.atPlace,hw]

theorem reduced_read [DecidableEq S] (u : R →ₗ[k] k) (v : S)
    (b : B.D v → B.D v → R) :
    u (s.reduced (T.dual R) (B.atPlace v b)) =
      T.inv v (fun g h => u (b (s.r v g) (s.r v h))) := by
  rw [T.reduced_place,T.read_place]

theorem reduced_value [DecidableEq S] (v : S) (b : B.D v → B.D v → k) :
    s.reduced (T.dual R) (B.atPlace v (fun g h => algebraMap k R (b g h))) =
      algebraMap k R (T.inv v (fun g h => b (s.r v g) (s.r v h))) := by
  rw [T.reduced_place]
  exact T.value R v (fun g h => b (s.r v g) (s.r v h))

theorem reduced_multiple [DecidableEq S] (v : S) (b : B.D v → B.D v → k) (a : R) :
    s.reduced (T.dual R) (B.atPlace v (fun g h => a * algebraMap k R (b g h))) =
      a * algebraMap k R (T.inv v (fun g h => b (s.r v g) (s.r v h))) := by
  change s.reduced _ (B.atPlace v (a • (fun g h => algebraMap k R (b g h)))) = _
  rw [Sites.atPlace_smul, map_smul, T.reduced_value, smul_eq_mul]

end Algebra
end Data


#print axioms Data.base_descends
#print axioms Data.descends
#print axioms Data.dual_descends
#print axioms Data.value
#print axioms Data.reduced_value
#print axioms Data.reduced_multiple
#print axioms Data.naturality

end Selmer.ScalarRealization
