import Bridge.HaarFiniteBoxes
import Bridge.ProcyclicInertiaGeneration

/-!
# Restricting product boxes to marked surjections

We may vary the selected primes and generators inside a box. The object
that controls its image is the family of inertia subgroups. The global
generation theorem supplies the image identity for locally constant maps.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace ECPoints.Conductor.HaarFinite.Fibres

open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement Selmer.Boxes Function
open scoped Classical

variable {G : Type} [CommGroup G]

def localImage (f : GQ →* G) (q : Nat.Primes) : Subgroup G :=
  (inertia q).map (f.comp (loc q))

/-- Stationary inertia and the images in the variable positions suffice.
Different positions need not have distinct images or distinct generators. -/
theorem range_eq {J : Type*} (f : GQ →* G) (prime : J → Nat.Primes)
    (fixed : Nat.Primes → Subgroup G) (slot : J → Subgroup G)
    (generation : f.range = ⨆ q, localImage f q)
    (permanent : ∀ q, fixed q ≤ localImage f q)
    (moving : ∀ i, localImage f (prime i) = slot i)
    (other : ∀ q, q ∉ Set.range prime → localImage f q ≤ fixed q) :
    f.range = (⨆ q, fixed q) ⊔ ⨆ i, slot i := by
  rw [generation]
  apply le_antisymm
  · refine iSup_le fun q => ?_
    by_cases h : q ∈ Set.range prime
    · obtain ⟨i,rfl⟩ := h
      exact (moving i).le.trans ((le_iSup slot i).trans le_sup_right)
    · exact (other q h).trans ((le_iSup fixed q).trans le_sup_left)
  · refine sup_le (iSup_mono permanent) (iSup_le fun i => ?_)
    exact (moving i).ge.trans (le_iSup (localImage f) (prime i))

variable {D : Type*} {I : D → Type*} {X : (d : D) → I d → Type*}

/-- A fixed outside specification and a finite product of possible marks.
Membership in the conductor cutoff and injectivity are checked separately. -/
structure Pattern (A : Draw X → GQ →* G) where
  fixed : D → Nat.Primes → Subgroup G
  slot : ∀ d, I d → Subgroup G
  prime : ∀ x : Draw X, I x.1 → Nat.Primes
  generation : ∀ x, (A x).range = ⨆ q, localImage (A x) q
  permanent : ∀ x q, fixed x.1 q ≤ localImage (A x) q
  moving : ∀ x i, localImage (A x) (prime x i) = slot x.1 i
  other : ∀ x q, q ∉ Set.range (prime x) → localImage (A x) q ≤ fixed x.1 q

namespace Pattern
variable {A : Draw X → GQ →* G} (P : Pattern A)

/-- Make an image pattern from the local data alone. Global generation
by rational inertia follows from local constancy. -/
def ofInertia (lc : ∀ x, IsLocallyConstant (A x)) (outside : D → Nat.Primes → Subgroup G)
    (inside : ∀ d, I d → Subgroup G) (place : ∀ x : Draw X, I x.1 → Nat.Primes)
    (fixed_le : ∀ x q, outside x.1 q ≤ localImage (A x) q)
    (at_place : ∀ x i, localImage (A x) (place x i) = inside x.1 i)
    (rest : ∀ x q, q ∉ Set.range (place x) → localImage (A x) q ≤ outside x.1 q) :
    Pattern A where
  fixed := outside
  slot := inside
  prime := place
  generation x := InertiaGeneration.range_eq (A x) (lc x)
  permanent := fixed_le
  moving := at_place
  other := rest

def onto (d : D) : Prop := (⨆ q, P.fixed d q) ⊔ (⨆ i, P.slot d i) = ⊤

theorem surjective_iff (x : Draw X) : Surjective (A x) ↔ P.onto x.1 := by
  rw [← MonoidHom.range_eq_top, range_eq (A x) (P.prime x) (P.fixed x.1) (P.slot x.1)
    (P.generation x) (P.permanent x) (P.moving x) (P.other x)]
  rfl

abbrev Retained := Draw (fun (d : {d // P.onto d}) (i : I d.val) => X d.val i)

def forget (x : P.Retained) : Draw X := ⟨x.1.val, x.2⟩

/-- Restrict before any inside draws. Exactly the same tuples survive
as when one filters the entire population by surjectivity. -/
def equiv : P.Retained ≃ {x : Draw X // Surjective (A x)} where
  toFun x := ⟨P.forget x, (P.surjective_iff _).mpr x.1.property⟩
  invFun x := ⟨⟨x.val.1, (P.surjective_iff _).mp x.property⟩, x.val.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem forget_injective : Injective P.forget := by
  intro x y h
  exact P.equiv.injective (Subtype.ext h)

theorem forget_surjective (x : P.Retained) : Surjective (A (P.forget x)) :=
  (P.equiv x).property

variable [Fintype G] (lc : ∀ x : Draw X, IsLocallyConstant (A x))

def mark (x : P.Retained) : MarkedExt G :=
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  ⟨A (P.forget x), (lc _).continuous, P.forget_surjective x⟩

theorem mark_injective (hinj : Injective A) : Injective (P.mark lc) :=
  fun _ _ h => P.forget_injective (hinj (congrArg Subtype.val h))

theorem mark_mem {Y : ℝ}
    (bound : ∀ x : Draw X, Surjective (A x) →
      (kwConductor (IntermediateField.fixedField (A x).ker) : ℝ) ≤ Y)
    (x : P.Retained) : P.mark lc x ∈ MarkedSpace G Y :=
  bound (P.forget x) (P.forget_surjective x)

end Pattern
end ECPoints.Conductor.HaarFinite.Fibres

#print axioms ECPoints.Conductor.HaarFinite.Fibres.range_eq
#print axioms ECPoints.Conductor.HaarFinite.Fibres.Pattern.ofInertia
#print axioms ECPoints.Conductor.HaarFinite.Fibres.Pattern.equiv
#print axioms ECPoints.Conductor.HaarFinite.Fibres.Pattern.mark_injective
#print axioms ECPoints.Conductor.HaarFinite.Fibres.Pattern.mark_mem
