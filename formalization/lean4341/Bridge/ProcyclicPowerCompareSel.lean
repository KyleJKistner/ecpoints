import Bridge.ProcyclicPowerCompareGeom

/-!
# Transport of the finite and infinite Selmer groups

A bijection on geometric points propagates to every chosen algebraic
closure. A class in finite cohomology satisfies the Kummer condition
exactly when a geometric primitive exists. No extension of a given
abstract Galois-module isomorphism to an algebraic map is inferred.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

namespace ECPoints.Global.CyclotomicVariety.Push
open CategoryTheory AlgebraicGeometry SAV
open scoped MonObj

variable {k : Type} [Field k] (A B : AbVar k)
  (f : A.sch ⟶ B.sch) [IsMonHom f]
  (h : Function.Bijective (point A B f (AlgebraicClosure k)))
  (K : Type) [Field K] [Algebra k K] (n : ℕ)
include h

local notation "F₀" => point A B f (AlgebraicClosure K)

theorem cycle_bijective : Function.Bijective (cycle A B f K) := by
  have hb := point_bijective A B f h (AlgebraicClosure K)
  constructor
  · intro x y e
    exact Subtype.ext (funext fun σ => hb.1 (congrArg (fun z : B.Z K => z.val σ) e))
  · intro y
    let e := AddEquiv.ofBijective (F₀) hb
    let x := fun σ => e.symm (y.val σ)
    have hx : ∀ σ, (F₀) (x σ) = y.val σ := fun σ => e.apply_symm_apply _
    refine ⟨⟨x,y.property.1.comp e.symm,?_⟩,Subtype.ext (funext hx)⟩
    intro σ τ
    apply hb.1
    rw [map_add,act_point,hx,hx,hx]
    exact y.property.2 σ τ


theorem finiteCycle_bijective : Function.Bijective (finiteCycle A B f K n) := by
  have hb := cycle_bijective A B f h K
  constructor
  · intro x y e
    exact Subtype.ext (hb.1 (congrArg Subtype.val e))
  · intro y
    obtain ⟨x,hx⟩ := hb.2 y.val
    refine ⟨⟨x,?_⟩,Subtype.ext hx⟩
    change n • x = 0
    apply hb.1
    rw [map_nsmul,hx,map_zero]
    exact y.property

theorem finiteClass_bijective : Function.Bijective (finiteClass A B f K n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z,rfl⟩ := A.mkHn_surjective K n x
    rw [finiteClass_mk,B.mkHn_eq_zero] at hx
    rw [A.mkHn_eq_zero]
    have hb := point_bijective A B f h (AlgebraicClosure K)
    obtain ⟨Q,hQ,hz⟩ := hx
    obtain ⟨P,rfl⟩ := hb.2 Q
    refine ⟨P,hb.1 ?_,(cycle_bijective A B f h K).1 ?_⟩
    · rw [map_nsmul,hQ,map_zero]
    · rw [cycle_d]
      exact hz
  · intro y
    obtain ⟨z,rfl⟩ := B.mkHn_surjective K n y
    obtain ⟨x,rfl⟩ := (finiteCycle_bijective A B f h K n).2 z
    exact ⟨A.mkHn K n x,rfl⟩


theorem kummer_iff [CharZero K] (x : A.Hn K n) :
    (∃ P, A.IsKummer K n P x) ↔ ∃ R, B.IsKummer K n R (finiteClass A B f K n x) := by
  refine ⟨fun ⟨_,hP⟩ => ⟨_,kummer A B f K n hP⟩,?_⟩
  obtain ⟨z,rfl⟩ := A.mkHn_surjective K n x
  rw [← B.toWC_eq_zero,finiteClass_mk,B.toWC_mk,B.mkClass_eq_zero,
      ← A.toWC_eq_zero,A.toWC_mk,A.mkClass_eq_zero]
  rintro ⟨Q,hQ⟩
  obtain ⟨P,rfl⟩ := (point_bijective A B f h (AlgebraicClosure K)).2 Q
  refine ⟨P,(cycle_bijective A B f h K).1 ?_⟩
  rw [cycle_d]
  exact hQ

variable [NumberField K]

theorem selmer_iff (x : A.Hn K n) :
    x ∈ A.Sel K n ↔ finiteClass A B f K n x ∈ B.Sel K n := by
  refine ⟨selmer A B f K n,fun hx v => ?_⟩
  specialize hx v
  rw [finiteClass_res] at hx
  exact (kummer_iff A B f h v.Completion n _).mpr hx

theorem level_bijective : Function.Bijective (level A B f K n) := by
  have hb := finiteClass_bijective A B f h K n
  refine ⟨fun _ _ e => Subtype.ext (hb.1 (congrArg Subtype.val e)),?_⟩
  intro y
  obtain ⟨x,hx⟩ := hb.2 y.val
  exact ⟨⟨x,(selmer_iff A B f h K n x).mpr (hx.symm ▸ y.property)⟩,Subtype.ext hx⟩


variable (p : ℕ)

theorem limit_bijective : Function.Bijective (limit A B f K p) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨i,y,rfl⟩ := A.exists_ofLevel K p x
    rw [limit_ofLevel] at hx
    obtain ⟨j,hij,hj⟩ := B.ofLevel_zero K p i _ hx
    have ez : A.transition K p i j hij y = 0 := by
      apply (level_bijective A B f h K (p ^ j)).1
      rw [← level_transition,hj,map_zero]
    rw [← A.ofLevel_transition K p hij,ez,map_zero]
  · intro y
    obtain ⟨i,z,rfl⟩ := B.exists_ofLevel K p y
    obtain ⟨x,rfl⟩ := (level_bijective A B f h K (p ^ i)).2 z
    exact ⟨A.ofLevel K p i x,limit_ofLevel A B f K p i x⟩

def selEquiv : A.SelInf K p ≃+ B.SelInf K p :=
  AddEquiv.ofBijective (limit A B f K p) (limit_bijective A B f h K p)

end ECPoints.Global.CyclotomicVariety.Push

#print axioms ECPoints.Global.CyclotomicVariety.Push.finiteClass_bijective
#print axioms ECPoints.Global.CyclotomicVariety.Push.kummer_iff
#print axioms ECPoints.Global.CyclotomicVariety.Push.selmer_iff
#print axioms ECPoints.Global.CyclotomicVariety.Push.level_bijective
#print axioms ECPoints.Global.CyclotomicVariety.Push.selEquiv
