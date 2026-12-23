import MRField.Release.Selmer.MixedTraceBase
import MRField.Release.Selmer.ProjectiveTablesTrace

/-!
# Mixed-characteristic compact traces

Start with ordinary scalar invariants and reciprocity over ℤ/n, for instance
n = p^a. Extend to any finite commutative ℤ/n-algebra by summing over the
finitely many values of a table. Linear forms over ℤ/n separate points even
when the coefficient module is not free. This gives linearity, descent and
naturality without a residue field section or flatness.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.MixedTrace
open Boundary Primitive RawFibre TraceExtension Subcomplex ResidualRows

section Extension
variable {R X B : Type*} [CommRing R] [CommRing B] [Algebra R B] [Finite B]

/-- Extend a scalar form to tables on any set by partitioning into fibres. -/
private def vec (t : (X → R) →ₗ[R] R) (a : X → B) : B := by
  classical
  letI := Fintype.ofFinite B
  exact ∑ b : B, t (fun i => if a i = b then 1 else 0) • b

private theorem vec_read (t : (X → R) →ₗ[R] R) (u : B →ₗ[R] R) (a : X → B) :
    u (vec t a) = t (fun i => u (a i)) := by
  classical
  letI := Fintype.ofFinite B
  have eq (z : X → R) (b : B) : u (t z • b) = t (u b • z) := by
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  rw [vec,map_sum]
  simp_rw [eq]
  rw [← map_sum]
  apply congrArg t
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single (a i)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

private def coeff (sep : Separates R B) (t : (X → R) →ₗ[R] R) : (X → B) →ₗ[B] B where
  toFun := vec t
  map_add' a b := by
    apply sep
    intro u
    rw [map_add,vec_read,vec_read,vec_read,← map_add]
    exact congrArg t (funext (fun i => map_add u _ _))
  map_smul' b a := by
    apply sep
    intro u
    rw [vec_read]
    exact (vec_read t (u.comp (LinearMap.mulLeft R b)) a).symm

end Extension

namespace Data
variable {Γ S R : Type*} [Group Γ] [Fintype S] [CommRing R]
    {A : Sites Γ S} {χ : Γ →* R} {N : Γ → Filter Γ}
    {O : ∀ v, A.D v → Filter (A.D v)} (T : Data A χ N O) (h : SelfInjective R)

section Algebra
variable (B : Type*) [CommRing B] [Algebra R B] [Finite B] (sep : Separates R B)

def changeTrace : A.Top B →ₗ[B] B :=
  (coeff sep ((T.base h).comp (pack A R).symm.toLinearMap)).comp (pack A B).toLinearMap

/-- Each scalar reading of the extended trace is the original trace applied
to the corresponding reading of all entries. -/
theorem read (u : B →ₗ[R] R) (z : A.Top B) :
    u (T.changeTrace h B sep z) = T.base h (change A u z) := by
  let t := (T.base h).comp (pack A R).symm.toLinearMap
  change u (vec t (pack A B z)) = _
  rw [vec_read,← change_pack]
  simp only [t,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

theorem read_place [DecidableEq S] (u : B →ₗ[R] R) (v : S) (b : A.D v → A.D v → B) :
    u (T.changeTrace h B sep (A.atPlace v b)) =
      T.localForm h v (fun g i => u (b g i)) := by
  rw [T.read]
  have e : change A u (A.atPlace v b) =
      A.atPlace v (fun g i => u (b g i)) := by
    apply Prod.ext
    · funext g i j
      exact map_zero u
    · funext w g i
      by_cases hw : w = v
      · subst w
        simp [change,Sites.atPlace]
      · simp [change,Sites.atPlace,hw]
  rw [e,Sites.atPlace,T.base_local,Finset.sum_eq_single v]
  · simp
  · intro w _ hw
    simp [hw]
  · simp

omit [Finite B] in
private theorem functional_mul (u : B →ₗ[R] R) (x : R) (a : B) :
    u (algebraMap R B x * a) = x * u a := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

omit [Fintype S] [Finite B] in
/-- Reading a scalar cocycle through any linear form preserves both its
continuity and its cocycle identity. -/
theorem read_cycle (u : B →ₗ[R] R)
    (z : cycles ((algebraMap R B).toMonoidHom.comp χ) N) :
    (fun g i => u (z.val g i)) ∈ cycles χ N := by
  have a : LC₂ N z.val ∧ d₂ ((algebraMap R B).toMonoidHom.comp χ) z.val = 0 := z.property
  constructor
  · intro g i
    obtain ⟨U,hU,V,hV,e⟩ := a.1 g i
    exact ⟨U,hU,V,hV,fun x hx y hy => congrArg u (e x hx y hy)⟩
  · change d₂ χ _ = 0
    funext g i j
    have e := congrArg u (congrFun (congrFun (congrFun a.2 g) i) j)
    change u (algebraMap R B (χ g) * z.val i j - z.val (g*i) j +
      z.val g (i*j) - z.val g i) = u 0 at e
    rw [map_sub,map_add,map_sub,functional_mul,map_zero] at e
    exact e

/-- The trace of an arbitrary family of local cocycles is determined by
the given scalar invariants, tested against every linear functional. -/
theorem read_local_cycles (u : B →ₗ[R] R)
    (z : ∀ v, cycles ((algebraMap R B).toMonoidHom.comp (χ.comp (A.loc v))) (O v)) :
    u (T.changeTrace h B sep (0,fun v => (z v).val)) =
      ∑ v, T.inv v ⟨fun g i => u ((z v).val g i), read_cycle B u (z v)⟩ := by
  rw [T.read]
  have e : change A u (0,fun v => (z v).val) =
      (0,fun v g i => u ((z v).val g i)) := by
    apply Prod.ext
    · funext g i j
      exact map_zero u
    · rfl
  rw [e,T.base_local]
  apply Finset.sum_congr rfl
  exact fun v _ => T.localForm_eval h v ⟨_,read_cycle B u (z v)⟩

omit [Fintype S] [Finite B] in
private theorem cob_read (u : B →ₗ[R] R) (a : Γ → Γ → B) (b : ∀ v, A.D v → B) :
    change A u (cob A ((algebraMap R B).toMonoidHom.comp χ) a b) =
      cob A χ (fun g i => u (a g i)) (fun v g => u (b v g)) := by
  apply Prod.ext
  · funext g i j
    simp only [change,cob,Bar.s2,d₂,MonoidHom.comp_apply,map_sub,map_add]
    exact congrArg (fun x => x - u (a (g*i) j) + u (a g (i*j)) - u (a g i))
      (functional_mul B u (χ g) (a i j))
  · funext v g i
    simp only [change,cob,Bar.s1,Sites.restrict₂,Pi.sub_apply,MonoidHom.comp_apply,
      map_sub,map_add]
    exact congrArg (fun x => u (a (A.loc v g) (A.loc v i)) -
      (x - u (b v (g*i)) + u (b v g))) (functional_mul B u (χ (A.loc v g)) (b v i))

theorem change_descends : Descends A ((algebraMap R B).toMonoidHom.comp χ)
    (T.changeTrace h B sep) N O := by
  intro a b ha hb
  apply sep
  intro u
  rw [map_zero,T.read,cob_read]
  apply T.base_descends
  · intro g i
    obtain ⟨U,hU,V,hV,e⟩ := ha g i
    exact ⟨U,hU,V,hV,fun x hx y hy => congrArg u (e x hx y hy)⟩
  · exact fun v g => (hb v g).mono fun _ e => congrArg u e

theorem change_value [DecidableEq S] (v : S) (z : cycles (χ.comp (A.loc v)) (O v)) :
    T.changeTrace h B sep (A.atPlace v (fun g i => algebraMap R B (z.val g i))) =
      algebraMap R B (T.inv v z) := by
  apply sep
  intro u
  have e (x : R) : u (algebraMap R B x) = x * u 1 := by
    simpa only [mul_one] using functional_mul B u x 1
  have a : (fun g i => u (algebraMap R B (z.val g i))) = u 1 • z.val := by
    funext g i
    rw [e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [T.read_place, a, map_smul, T.localForm_eval, e, smul_eq_mul, mul_comm]

/-- Naturality holds on raw tables, including across nonflat quotients. -/
theorem natural {C : Type*} [CommRing C] [Algebra R C] [Finite C]
    (sep' : Separates R C) (f : B →ₐ[R] C) (z : A.Top B) :
    T.changeTrace h C sep' (change A f z) = f (T.changeTrace h B sep z) := by
  apply sep'
  intro u
  rw [T.read]
  exact (T.read h B sep (u.comp f.toLinearMap) z).symm

end Algebra

section Cyclic

variable {n : ℕ} {χ' : Γ →* ZMod n} (D : Data A χ' N O)
    (hn : 0 < n) {B : Type*} [CommRing B] [Finite B] (φ : ZMod n →+* B)

/-- The compact trace with coefficients in any finite ring receiving ℤ/n. -/
def trace : A.Top B →ₗ[B] B :=
  letI := φ.toAlgebra
  D.changeTrace (zmod hn) B (zmod_separates hn B)

theorem descends : Descends A (φ.toMonoidHom.comp χ') (D.trace hn φ) N O := by
  letI := φ.toAlgebra
  exact D.change_descends (zmod hn) B (zmod_separates hn B)

/-- Normalization on any scalar two-cocycle placed at a single site. -/
theorem value [DecidableEq S] (v : S) (z : cycles (χ'.comp (A.loc v)) (O v)) :
    D.trace hn φ (A.atPlace v (fun g i => φ (z.val g i))) = φ (D.inv v z) := by
  letI := φ.toAlgebra
  exact D.change_value (zmod hn) B (zmod_separates hn B) v z

theorem multiple [DecidableEq S] (v : S) (z : cycles (χ'.comp (A.loc v)) (O v)) (a : B) :
    D.trace hn φ (A.atPlace v (fun g i => a * φ (z.val g i))) = a * φ (D.inv v z) := by
  change D.trace hn φ (A.atPlace v (a • (fun g i => φ (z.val g i)))) = _
  rw [Sites.atPlace_smul,map_smul,D.value,smul_eq_mul]

/-- No compatibility restriction beyond the composite coefficient map is needed. -/
theorem naturality {C : Type*} [CommRing C] [Finite C] (f : B →+* C) (z : A.Top B) :
    D.trace hn (f.comp φ) (change A f z) = f (D.trace hn φ z) := by
  letI := φ.toAlgebra
  letI := (f.comp φ).toAlgebra
  let j : B →ₐ[ZMod n] C := { f with commutes' := fun _ => rfl }
  exact D.natural (zmod hn) B (zmod_separates hn B) (zmod_separates hn C) j z

variable {k : Type*} [Field k] {ρ : B →+* k} (onto : Function.Surjective ρ)

/-- The residue-field trace used in the paired model is exactly the one
constructed directly from the ordinary integral data, even on raw tables. -/
theorem reduced_eq [Finite k] :
    reducedTrace A onto (D.trace hn φ) = D.trace hn (ρ.comp φ) :=
  (trace_unique onto (fun z => D.naturality hn φ ρ z)).symm

/-- Two integral coefficient rings with the same residue field give exactly
the same reduced trace. No map between the rings is required. -/
theorem reduced_congr {C : Type*} [CommRing C] [Finite C] (ψ : ZMod n →+* C)
    {π : C →+* k} (onto' : Function.Surjective π) :
    reducedTrace A onto (D.trace hn φ) = reducedTrace A onto' (D.trace hn ψ) := by
  letI : Finite k := Finite.of_surjective _ onto
  rw [D.reduced_eq,D.reduced_eq,coefficient_unique hn (ρ.comp φ) (π.comp ψ)]

theorem reduced_descends {χ₀ : Γ →* k} (e : ∀ g, ρ (φ (χ' g)) = χ₀ g) :
    Descends A χ₀ (reducedTrace A onto (D.trace hn φ)) N O :=
  reducedTrace_descends onto e (D.descends hn φ)

theorem reduced_value [DecidableEq S] (v : S) (z : cycles (χ'.comp (A.loc v)) (O v)) :
    reducedTrace A onto (D.trace hn φ) (A.atPlace v (fun g i => ρ (φ (z.val g i)))) =
      ρ (φ (D.inv v z)) := by
  letI : Finite k := Finite.of_surjective _ onto
  rw [D.reduced_eq]
  exact D.value hn (ρ.comp φ) v z

end Cyclic
end Data
end Selmer.MixedTrace

#print axioms Selmer.MixedTrace.Data.change_descends
#print axioms Selmer.MixedTrace.Data.read_local_cycles
#print axioms Selmer.MixedTrace.Data.change_value
#print axioms Selmer.MixedTrace.Data.natural
#print axioms Selmer.MixedTrace.Data.trace
#print axioms Selmer.MixedTrace.Data.descends
#print axioms Selmer.MixedTrace.Data.value
#print axioms Selmer.MixedTrace.Data.multiple
#print axioms Selmer.MixedTrace.Data.naturality
#print axioms Selmer.MixedTrace.Data.reduced_eq
#print axioms Selmer.MixedTrace.Data.reduced_congr
#print axioms Selmer.MixedTrace.Data.reduced_descends
#print axioms Selmer.MixedTrace.Data.reduced_value
