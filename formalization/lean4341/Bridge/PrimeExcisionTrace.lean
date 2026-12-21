import Bridge.PrimeExcisionTerms
import Bridge.PrimeInvariantSupport

/-!
# Compact scalar traces on nested rational supports

Use the actual globally normalized local invariants for each support.
Old cohomology classes have the same scalar value under enlargement.
The global H³ terms vanish by the arithmetic cohomological dimension
bound, and the two traces agree over every finite-dimensional algebra
over the residual prime field.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 60000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical

attribute [local instance] Site.grp Site.top Site.cont Site.sep
variable (e : Embeddings) {s t : Set Nat.Primes} (M : Marks s) (L : Marks t)
  (i : s ⊆ t) {p : Nat.Primes} (hp : p ∈ s)
  [Fintype s] [Fintype t]
local notation "k" => ZMod p
local notation "χ₀" => character hp
local notation "B" => middle e M t
local notation "F" => O e s t
local notation "J" => retain M t
local notation "R" => arrow e M L i
local notation "A" => sites e L
local notation "j" => old i
local notation "r" => Retain.drop (retain M t) (middle e M t)
local notation "c" => Retain.continuous (retain M t) (middle e M t) (𝓝) (O e s t)
local notation "h" => arrow_cont e M L i
local notation "C" => scalar e M hp

variable (odd : 2 < p.val)


abbrev normalized : Data (sites e M) (χ₀) (𝓝) (fun _ => 𝓝) :=
  Data.ofLocal (sites e M) (globalConditions hp) (localConditions e hp)
    (site_cont e M) (invariant e hp odd) (global_sum e hp odd)

theorem normalized_inv (v : s) (z : ScalarRealization.cycles ((χ₀).comp (loc e s v.val)) (𝓝)) :
    (normalized e M hp odd).inv v z.val = invariant e hp odd v ((localConditions e hp v).cls z) :=
  Data.ofLocal_inv (sites e M) (globalConditions hp) (localConditions e hp)
    (site_cont e M) (invariant e hp odd) (global_sum e hp odd) v z

section Shift

variable {ξ η : GKS (supQ t) →* ZMod p} (eq : ξ = η)
  (V : Data (sites e L) η (𝓝) (fun _ => 𝓝))

def shift (eq : ξ = η) : Data (sites e L) ξ (𝓝) (fun _ => 𝓝) :=
  eq.symm ▸ V

theorem shift_inv (v : t) (z : GQp v.val → GQp v.val → ZMod p) :
    (shift e L V eq).inv v z = V.inv v z := by
  subst η
  rfl

end Shift

abbrev enlarged : Data (A) ((χ₀).comp (project i)) (𝓝) (fun _ => 𝓝) :=
  shift e L (normalized e L (i hp) odd) (project_char i hp)

private theorem shift_cycle {G : Type} [Group G] [TopologicalSpace G] {ξ η : G →* ZMod p}
    (eq : ξ = η) (x : ScalarRealization.cycles ξ (𝓝)) :
    ∃ y : ScalarRealization.cycles η (𝓝), x.val = y.val := by
  subst η
  exact ⟨x,rfl⟩

def Reads {ξ : GKS (supQ s) →* ZMod p}
    (U : Data (sites e M) ξ (𝓝) (fun _ => 𝓝)) : Prop :=
  ∀ (v : s) (x : ScalarRealization.cycles (ξ.comp (loc e s v.val)) (𝓝))
    (y : ScalarRealization.cycles ((χ₀).comp (loc e s v.val)) (𝓝)),
    x.val = y.val → U.inv v x.val = invariant e hp odd v ((localConditions e hp v).cls y)

theorem reads {ξ : GKS (supQ s) →* ZMod p} (eq : ξ = (χ₀)) :
    Reads e M hp odd (shift e M (normalized e M hp odd) eq) := by
  subst ξ
  intro v x y eq
  rw [Subtype.ext eq]
  exact normalized_inv e M hp odd v y

theorem align_of_reads
    (U : Data (sites e M) (χ₀) (𝓝) (fun _ => 𝓝))
    (V : Data (sites e L) ((χ₀).comp (project i)) (𝓝) (fun _ => 𝓝))
    (hU : Reads e M hp odd U) (hV : Reads e L (i hp) odd V) :
    Agree e M L i hp U V := by
  intro v x y eq
  have ea := congrArg (fun ξ => MonoidHom.comp ξ (loc e t (old i v).val)) (project_char i hp)
  obtain ⟨z,hz⟩ := shift_cycle ea y
  refine (hU v x x rfl).trans ?_
  refine (invariant_enlarge e hp odd M i v x z (eq.trans hz)).trans ?_
  exact (hV _ y z hz).symm

theorem aligned : Agree e M L i hp (normalized e M hp odd) (enlarged e L i hp odd) :=
  align_of_reads e M L i hp odd _ _ (reads e M hp odd rfl) (reads e L (i hp) odd (project_char i hp))

include odd in
theorem vanishing : Compact.Vanishing (χ₀) (𝓝) :=
  ArithDual.scalar_CD (globalConditions hp) (bound_cd hp odd (Set.toFinite s))

omit [Fintype s] in
include odd in
theorem vanishing_large : Compact.Vanishing ((χ₀).comp (project i)) (𝓝) := by
  rw [project_char]
  exact vanishing (i hp) odd


local notation "U₀" => normalized e M hp odd
local notation "U₁" => enlarged e L i hp odd

theorem old_contribution (v : s) (a : ∀ w, ((C) w).H2) :
    (r).contribution (χ := (χ₀)) (c) (U₀) v ((C) ((J).i v)) (a ((J).i v)) =
      (R).contribution (h) (U₁) (old i v) ((C) ((R).j (old i v))) (a ((R).j (old i v))) :=
  matchOld e M L i hp (U₀) (U₁) (aligned e M L i hp odd) v a

theorem compare_sums : (r).EqualSum (χ := (χ₀)) (O := (F)) (R) (U₀) (U₁) :=
  equal_sum e M L i hp (U₀) (U₁) (aligned e M L i hp odd)

variable (D : Type*) [CommRing D] [Algebra (ZMod p) D] [FiniteDimensional (ZMod p) D]

/-- Agreement on compact scalar cycles and a cochain homotopy.
The two conclusions are the projections of this theorem. -/
theorem compare :
    TraceAgreement (ξ := (χ₀)) (r) (R) (U₀) (U₁) D (𝓝) (F) :=
  compare_of_agree e M L i hp (U₀) (U₁) (aligned e M L i hp odd) (vanishing hp odd) D

end ECPoints.Global.Prime.Excision
#print axioms ECPoints.Global.Prime.Excision.old_contribution
#print axioms ECPoints.Global.Prime.Excision.compare
#print axioms ECPoints.Global.Prime.Excision.vanishing_large
