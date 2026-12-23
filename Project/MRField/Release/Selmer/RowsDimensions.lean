import MRField.Release.Selmer.RowsHalf
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Numerical half-dimension test on ordinary local cohomology

Degree one cohomology here is the quotient of actual continuous local
cocycles by principal cocycles. The positive space is their image in
that quotient. None of the spaces of raw cochains need be finite.
-/
set_option autoImplicit false
open Module (Basis)
noncomputable section
namespace Selmer.ResidualRows
open Filter Primitive Bar Boundary ContinuousFibre

variable {k V Γ S : Type*} [Field k] [AddCommGroup V] [Module k V] [Group Γ]
    (A : Sites Γ S) (L : Γ →* Module.End k V) (M : ∀ v, A.D v → Filter (A.D v))

def localCycles : Submodule k (AtOne A V) where
  carrier := {x | Cycle A L M x}
  zero_mem' := by
    refine ⟨fun _ _ => Eventually.of_forall fun _ => rfl,?_⟩
    funext v g h
    simp [ld,d1]
  add_mem' := by
    intro a b ha hb
    refine ⟨fun v g => ((ha.1 v g).and (hb.1 v g)).mono fun _ e =>
      congrArg₂ (· + ·) e.1 e.2,?_⟩
    have e : ld A L (a+b) = ld A L a + ld A L b := by
      funext v g h
      simp only [ld,d1,Pi.add_apply,map_add]
      abel
    rw [e,ha.2,hb.2,add_zero]
  smul_mem' := by
    intro r a ha
    refine ⟨fun v g => (ha.1 v g).mono fun _ e => congrArg (r • ·) e,?_⟩
    have e : ld A L (r • a) = r • ld A L a := by
      funext v g h
      simp only [ld,d1,Pi.smul_apply,map_smul,smul_sub,smul_add]
    rw [e,ha.2,smul_zero]

def localBoundaries : Submodule k (localCycles A L M) where
  carrier := {x | ∃ w, x.val = bd A L w}
  zero_mem' := ⟨0,by funext v g; simp [bd,d0]⟩
  add_mem' := by
    rintro x y ⟨w,hw⟩ ⟨z,hz⟩
    refine ⟨w+z,?_⟩
    rw [Submodule.coe_add,hw,hz]
    funext v g
    simp only [bd,d0,Pi.add_apply,map_add]
    abel
  smul_mem' := by
    rintro r x ⟨w,hw⟩
    refine ⟨r • w,?_⟩
    rw [Submodule.coe_smul_of_tower,hw]
    funext v g
    simp only [bd,d0,Pi.smul_apply,map_smul,smul_sub]

abbrev LocalH1 := (localCycles A L M) ⧸ localBoundaries A L M
abbrev localClass : localCycles A L M →ₗ[k] LocalH1 A L M := (localBoundaries A L M).mkQ

theorem localClass_eq (x y : localCycles A L M) :
    localClass A L M x = localClass A L M y ↔ ∃ w, x.val - y.val = bd A L w :=
  Submodule.Quotient.eq _

def positiveImage (U : Submodule k (AtOne A V)) : Submodule k (LocalH1 A L M) :=
  (U.comap (localCycles A L M).subtype).map (localClass A L M)

theorem mem_positiveImage (U : Submodule k (AtOne A V)) (z : LocalH1 A L M) :
    z ∈ positiveImage A L M U ↔
      ∃ x : localCycles A L M, x.val ∈ U ∧ localClass A L M x = z := Iff.rfl

variable {A L M} {U : Submodule k (AtOne A V)}

theorem boundary_cycle (act : ∀ v, LC₁ (M v) (L.comp (A.loc v))) (w : S → V) :
    Cycle A L M (bd A L w) :=
  ⟨fun v => d0_lc (act v) (w v),funext fun v => d1_d0 (L.comp (A.loc v)) (w v)⟩

/-- Coordinate functionals on the positive image extend to all local
tables while retaining the required vanishing on principal cochains. -/
theorem extend_local (act : ∀ v, LC₁ (M v) (L.comp (A.loc v)))
    (ℓ : positiveImage A L M U →ₗ[k] k) :
    ∃ r : AtOne A V →ₗ[k] k, (∀ w, r (bd A L w) = 0) ∧
      ∀ x : localCycles A L M, ∀ y : positiveImage A L M U,
        localClass A L M x = y.val → r x.val = ℓ y := by
  obtain ⟨a,ha⟩ := ℓ.exists_extend
  obtain ⟨r,hr⟩ := (a.comp (localClass A L M)).exists_extend
  have e (x : localCycles A L M) : r x.val = a (localClass A L M x) :=
    LinearMap.congr_fun hr x
  refine ⟨r,?_,?_⟩
  · intro w
    let x : localCycles A L M := ⟨bd A L w,boundary_cycle act w⟩
    have hx : localClass A L M x = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨w,rfl⟩
    exact (e x).trans (by rw [hx,map_zero])
  · intro x y hx
    rw [e,hx]
    exact LinearMap.congr_fun ha y

private theorem quotient_cover {H : Type*} [AddCommGroup H] [Module k H]
    [FiniteDimensional k H] (P : Submodule k H)
    (dim : Module.finrank k H ≤ 2 * Module.finrank k P) :
    ∃ q : (Fin (Module.finrank k P) → k) → (H ⧸ P), q 0 = 0 ∧ Function.Surjective q := by
  classical
  have le : Module.finrank k (H ⧸ P) ≤ Module.finrank k P := by
    apply Nat.le_of_add_le_add_right (b := Module.finrank k P)
    rw [P.finrank_quotient_add_finrank,← two_mul]
    exact dim
  let b := (Module.finBasis k (H ⧸ P)).equivFun
  let i := Fin.castLE le
  refine ⟨fun x => b.symm (x ∘ i), b.symm.map_zero, ?_⟩
  intro y
  let z : Fin (Module.finrank k P) → k := fun j =>
    if h : j.val < Module.finrank k (H ⧸ P) then b y ⟨j.val,h⟩ else 0
  have e : z ∘ i = b y := by
    funext j
    exact dif_pos j.isLt
  exact ⟨z, (congrArg b.symm e).trans (b.symm_apply_apply y)⟩

variable [FiniteDimensional k (LocalH1 A L M)]

private theorem representatives (U : Submodule k (AtOne A V))
    (dim : Module.finrank k (LocalH1 A L M) ≤ 2 * Module.finrank k (positiveImage A L M U)) :
    ∃ r : (Fin (Module.finrank k (positiveImage A L M U)) → k) → AtOne A V,
      r 0 = 0 ∧ ∀ a, Cycle A L M a → ∃ u b, b ∈ U ∧ ld A L b = 0 ∧
        ∃ w, a = b + bd A L w + r u := by
  let P := positiveImage A L M U
  obtain ⟨q,hq,onto⟩ := quotient_cover P dim
  let c := P.mkQ.comp (localClass A L M)
  have surj : Function.Surjective c :=
    P.mkQ_surjective.comp (localBoundaries A L M).mkQ_surjective
  choose t ht using fun u => surj (q u)
  let r (u) := t u - t 0
  refine ⟨fun u => (r u).val,by simp [r],?_⟩
  intro a ha
  let x : localCycles A L M := ⟨a,ha⟩
  obtain ⟨u,hu⟩ := onto (c x)
  have hz : c (x - r u) = 0 := by
    rw [map_sub,show c (r u) = q u by
      unfold r
      rw [map_sub,ht,ht,hq,sub_zero],hu,sub_self]
  have hp : localClass A L M (x - r u) ∈ P := (Submodule.Quotient.mk_eq_zero P).mp hz
  obtain ⟨y,hy,h⟩ := (mem_positiveImage A L M U _).mp hp
  obtain ⟨w,e⟩ := (localClass_eq A L M (x - r u) y).mp h.symm
  refine ⟨u,y.val,hy,y.property.2,w,?_⟩
  change a - (r u).val - y.val = bd A L w at e
  rw [← e]
  abel

theorem half_exists (act : ∀ v, LC₁ (M v) (L.comp (A.loc v)))
    (dim : Module.finrank k (LocalH1 A L M) ≤ 2 * Module.finrank k (positiveImage A L M U)) :
    Nonempty (Half A L M U (Fin (Module.finrank k (positiveImage A L M U)))) := by
  classical
  let P := positiveImage A L M U
  let b := Module.finBasis k P
  choose z hz ez using fun i => (mem_positiveImage A L M U _).mp (b i).property
  choose t ht et using fun i => extend_local act (b.coord i)
  obtain ⟨r,hr,cover⟩ := representatives U dim
  refine ⟨⟨fun i => (z i).val, hz, fun i => (z i).property.2,t,ht,?_,?_,r,hr,cover⟩⟩
  · intro i
    rw [et i (z i) (b i) (ez i),Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same]
  · intro i j h
    rw [et i (z j) (b j) (ez j),Basis.coord_apply,Basis.repr_self,
      Finsupp.single_eq_of_ne h]

/-- Supply the entire local frame from the ordinary numerical bound. -/
def half_of_dimension {N : Γ → Filter Γ} (G : Diagram A L N M)
    (dim : Module.finrank k (LocalH1 A L M) ≤
      2 * Module.finrank k (positiveImage A L M (plus G))) :
    Half A L M (plus G) (Fin (Module.finrank k (positiveImage A L M (plus G)))) :=
  Classical.choice (half_exists G.action dim)

end Selmer.ResidualRows

#print axioms Selmer.ResidualRows.localClass_eq
#print axioms Selmer.ResidualRows.extend_local
#print axioms Selmer.ResidualRows.half_of_dimension
