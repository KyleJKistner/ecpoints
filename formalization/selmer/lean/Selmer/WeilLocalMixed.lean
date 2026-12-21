import Selmer.WeilLocalIsotropy
import Selmer.MixedModelBasis
import Selmer.PositiveQuotientChange

/-!
# Extension of the two-term presentation to the mixed group ring

The scalar map from the integral DVR to the finite ring can fail to
be onto. We therefore extend the columns by linearity, including the
matrix of the differential. For a genuine quotient this recovers the
positive images defined directly using the integral lattice.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.WeilLocal
open Filter Primitive Bar ContinuousFibre KummerControl KummerPreimage FibreSubgroup

variable {R T G X Y E V I J : Type*} [CommRing R] [AddCommGroup T] [Module R T]
  [Group G] {π : R} {L : G →* Module.End R T} {N : G → Filter G}
  [CommRing E] [AddCommGroup V] [Module E V] {L' : G →* Module.End E V}
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  {P : Submodule R (H π L N)} {K : Lattice π L N} {F : Presentation P X Y}
  {m : ℕ}

/-- A specialization or a scalar extension over a finite quotient.
At a place fixed by the switches the untwisted map is equivariant. -/
structure Coeff (π : R) (L : G →* Module.End R T) (L' : G →* Module.End E V) where
  ρ : R →+* E
  kill : ∃ n : ℕ, ρ (π ^ n) = 0
  p : T →+ V
  smul : ∀ r x, p (r • x) = ρ r • p x
  act : ∀ g x, p (L g x) = L' g (p x)

namespace Coeff
variable (Q : Coeff π L L')

def ofLevel (q : Level π m L L') (kill : q.ρ (π ^ m) = 0) : Coeff π L L' :=
  ⟨q.ρ,⟨m,kill⟩,q.p,q.smul,q.act⟩

theorem continuous {z : G → T} (hz : z ∈ adic π N) : LC₁ N (Q.p ∘ z) := by
  obtain ⟨n,hn⟩ := Q.kill
  intro g
  apply (hz g n).mono
  rintro h ⟨a,ha⟩
  change Q.p (z h) = Q.p (z g)
  rw [← sub_eq_zero,← map_sub,ha,Q.smul,hn,zero_smul]

theorem closed (z : Z π L N) : d1 L' (Q.p ∘ z.val) = 0 := by
  have dz : d1 L z.val = 0 := z.property.2
  funext g h
  have e := congrArg Q.p (congrFun (congrFun dz g) h)
  simpa only [d1,map_sub,map_add,Q.act,Pi.zero_apply,map_zero,Function.comp_apply] using e

variable (U : F.Lift K) [Fintype I] [Fintype J]
  (e : Basis I R X) (u : Basis J R Y)

def a : (I → E) →ₗ[E] V :=
  (Pi.basisFun E I).constr E (fun i => Q.p (U.a (e i)))

def b : (J → E) →ₗ[E] (G → V) :=
  (Pi.basisFun E J).constr E (fun j => Q.p ∘ (U.b (u j)).val)

def δ (F : Presentation P X Y) (e : Basis I R X) (u : Basis J R Y) :
    (I → E) →ₗ[E] (J → E) :=
  (Pi.basisFun E I).constr E (fun i =>
    MixedModel.coordinates Q.ρ u (Pi.basisFun E J) (F.d (e i)))

theorem column₀ (i : I) :
    Q.a U e (Pi.basisFun E I i) = Q.p (U.a (e i)) := Basis.constr_basis _ _ _ _

theorem column₁ (j : J) :
    Q.b U u (Pi.basisFun E J j) = Q.p ∘ (U.b (u j)).val := Basis.constr_basis _ _ _ _

theorem coordinates (y : Y) :
    Q.b U u (MixedModel.coordinates Q.ρ u (Pi.basisFun E J) y) = Q.p ∘ (U.b y).val := by
  induction u.mem_span y using Submodule.span_induction with
  | mem y h =>
    obtain ⟨j,rfl⟩ := h
    rw [MixedModel.coordinates_self,Q.column₁]
  | zero =>
    rw [map_zero,map_zero,map_zero]
    exact funext fun _ => (map_zero Q.p).symm
  | add y z _ _ hy hz =>
    rw [map_add,map_add,hy,hz,map_add]
    exact funext fun _ => (map_add Q.p _ _).symm
  | smul r y _ hy =>
    rw [MixedModel.coordinates_smul,map_smul,hy,map_smul]
    exact funext fun _ => (Q.smul r _).symm

theorem chain (x : I → E) :
    d0 L' (Q.a U e x) = Q.b U u (Q.δ F e u x) := by
  have eq : principal L' ∘ₗ Q.a U e = Q.b U u ∘ₗ Q.δ F e u := by
    apply (Pi.basisFun E I).ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,Q.column₀,δ,
      Basis.constr_basis,Q.coordinates,← U.chain]
    funext g
    change L' g (Q.p (U.a (e i))) - Q.p (U.a (e i)) = Q.p (L g (U.a (e i)) - U.a (e i))
    rw [map_sub,Q.act]
  exact LinearMap.congr_fun eq x

theorem lc (y : J → E) : LC₁ N (Q.b U u y) := by
  change Q.b U u y ∈ c1 E V N
  induction (Pi.basisFun E J).mem_span y using Submodule.span_induction with
  | mem y h =>
    obtain ⟨j,rfl⟩ := h
    rw [Q.column₁]
    exact Q.continuous (U.b (u j)).property.1
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ r hy

theorem cycle (y : J → E) : d1 L' (Q.b U u y) = 0 := by
  have eq : coboundary L' ∘ₗ Q.b U u = 0 := by
    apply (Pi.basisFun E J).ext
    intro j
    rw [LinearMap.comp_apply,Q.column₁]
    exact Q.closed (U.b (u j))
  exact LinearMap.congr_fun eq y

def positive : Positive L' N :=
  Positive.short (Q.a U e) (Q.b U u) (Q.δ F e u) (Q.lc U u) (Q.chain U e u) (Q.cycle U u)

theorem ofLevel_positive (q : Level π m L L') (kill : q.ρ (π ^ m) = 0) :
    (ofLevel q kill).positive U e u = U.positive q :=
  U.short_eq q e u (Pi.basisFun E I) (Pi.basisFun E J)
    _ _ _ _ _ _ (fun i => ((ofLevel q kill).column₀ U e i).symm)
      (fun j => congrFun ((ofLevel q kill).column₁ U u j).symm)

end Coeff

namespace Data
variable [StarRing R] [IsDomain R] [CharZero R] [WfDvdMonoid R]
  [StarRing E] {A : Type*} [AddCommGroup A] {M : G →* AddMonoid.End A}
  {W : Tower π L N M} {f : Translation.Form R T} {χ : G →* R}
  {f' : Translation.Form E V} {χ' : G →* E} (s : Data W f χ)
  (integral : ∀ z : Z π L N, (B π L N).mkQ z ∈ P ↔ ∀ n, Principal M (W.t n ∘ z.val))
  (U : F.Lift K) (Q : Coeff π L L')
  (pair : ∀ x y, Q.ρ (f.pair x y) = f'.pair (Q.p x) (Q.p y))
  (char : ∀ g, Q.ρ (χ g) = χ' g)
  [Fintype I] [Fintype J]
  (e : Basis I R X) (u : Basis J R Y)

include s integral pair char in
omit [Fintype J] in
theorem columns : Active.Exact N f' L' χ' (fun j => Q.p ∘ (U.b (u j)).val) := by
  intro i j
  obtain ⟨c,hc,dc⟩ := s.generators integral U (u i) (u j)
  obtain ⟨n,hn⟩ := Q.kill
  refine ⟨Q.ρ ∘ c,?_,?_⟩
  · intro g
    apply (hc g n).mono
    rintro h ⟨r,hr⟩
    change Q.ρ (c h) = Q.ρ (c g)
    rw [← sub_eq_zero,← map_sub,hr,smul_eq_mul,map_mul,hn,zero_mul]
  · funext g h
    have eq := congrArg Q.ρ (congrFun (congrFun dc g) h)
    simpa only [s1,cup11,Function.comp_apply,map_sub,map_add,map_mul,char,pair,Q.act] using eq

include s integral pair char in
/-- Extend the finite primitives using the conjugated coefficients in
the second variable. No surjectivity is needed for the scalar map. -/
theorem mixed_exact : Active.Exact N f' L' χ' (Q.b U u) := by
  let b := Pi.basisFun E J
  let v (j : J) := Q.p ∘ (U.b (u j)).val
  have eq : Active.mix v (fun y j => b.repr y j) = Q.b U u := by
    funext y g
    have h := congrArg (Q.b U u) (b.sum_repr y)
    rw [map_sum] at h
    simpa only [Active.mix,b,v,Finset.sum_apply,map_smul,Pi.smul_apply,
      Q.column₁] using congrFun h g
  rw [← eq]
  exact (s.columns integral U Q pair char u).extend _

include s integral pair char in
theorem mixed_good : (Q.positive U e u).Good f' χ' :=
  Positive.short_good _ _ _ _ _ _ _ _ (s.mixed_exact integral U Q pair char u)

end Data
end Selmer.WeilLocal

#print axioms Selmer.WeilLocal.Coeff.chain
#print axioms Selmer.WeilLocal.Coeff.positive
#print axioms Selmer.WeilLocal.Coeff.ofLevel_positive
#print axioms Selmer.WeilLocal.Data.mixed_exact
#print axioms Selmer.WeilLocal.Data.mixed_good
