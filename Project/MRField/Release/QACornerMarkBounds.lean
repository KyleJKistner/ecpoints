import MRField.Release.QACornerInertia
import MRField.Release.QACornerAdjustment

/-! # The two inertia colors after projection

The normalization and common readings may be supplied before
projection. A guaranteed power in the image, such as the left
auxiliary power for the finite pairing, is credited to each bound.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8700
namespace QACorner.Grid
open MRField MRField.Orbit Finset QAInterp
open MRChecks.Power MRChecks.Interpolation
open scoped Classical
variable {K : Type} [Field K] [NumberField K] (A : SAV.AbVar K)
    {p t m l M : ℕ} [hp : Fact p.Prime]
    (F : QAInterp.Grid K p m t l M) (u v : Fin l → Fin M)
    (b : Bool) (z : Fin l) (J : Finset (Fin l))
local notation "G" => SAV.GK K
local notation "π" => Coeff.pi p t
local notation "T" => QAInterp.Trace A p t
local notation "D" => insert z J
local notation "η" => atVertex F u v b
local notation "sig" => actSign p t b
local notation "B" => QAInterp.base F u v sig (actionOn A p t)
local notation "q" => trace A p t
local notation "a" => QAInterp.slope F u v sig

open MRScout.Lattice
variable {A F u v b z J} (P : Interpolant A F u v b z J)
    {N : Type} [AddCommGroup N] {E : AddMonoid.End N} {c : ℕ}
    (β : DiscreteAction (SAV.GK K) N)
    (s : Scale (Primary.operator p (Change.D A p t K)) E c)
    {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    (r : Readings (Coeff.pi p t) V E)
local notation "ram" => ramified p t (pointAction A K) (η D) (lc F u v b D)
local notation "α" => Change.model A (η D) (lc F u v b D)

variable {P β s r} {h : ℕ} (U : Adjustment P β s r h)
local notation "map₀" => Readings.project q r ram s (Adjustment.full U) (Adjustment.sep U)
local notation "div₀" => Adjustment.division U
local notation "C" => Facets.Division.facets div₀

open OAI.NumberTheory.Transcendence Arith Arith.Local
local notation "rot₀" => QAInterp.rot F u v sig

structure MarkBounds (g₀ g₁ : G) : Prop where
  old : P.normal map₀ ∅ g₀ h
  new : P.normal map₀ {z} g₁ (h+1)
  same : ∀ I ⊆ J, map₀ (P.x I g₀ - P.x ∅ g₀) ∈ multiples π (h + #J) V

theorem precision {n j m₀ : ℕ} (depth : ∀ x, map₀ x ∈ multiples π j V)
    (enough : m₀ ≤ n + j) {x : T} (e : x ∈ multiples π n T) :
    map₀ x ∈ multiples π m₀ V := by
  obtain ⟨y,rfl⟩ := e
  obtain ⟨t,ht⟩ := depth y
  exact weaken π enough ⟨t,by rw [map_smul,ht,pow_add π,mul_smul]⟩

theorem MarkBounds.of_mono {n d j k₀ k₁ : ℕ} {τ : Fin l → Fin M → G} {list : Fin d → G}
    (mono : QAInterp.Mono π τ list u v J P.x n)
    {g₀ g₁ : G} (eq : g₀ = τ z (u z))
    (depth : ∀ x, map₀ x ∈ multiples π j V)
    (enough : h + #J ≤ n + j) (first : h ≤ k₀ + j) (second : h+1 ≤ k₁ + j)
    (old : P.x ∅ g₀ - QAInterp.digit (rot₀ ∅ g₀) • P.shift ∈ multiples π k₀ T)
    (new : P.x {z} g₁ - QAInterp.digit (rot₀ {z} g₁) • P.shift ∈ multiples π k₁ T) :
    MarkBounds U g₀ g₁ := by
  refine ⟨precision U depth first old,precision U depth second new,?_⟩
  intro H sub
  rw [eq]
  exact precision U depth enough (common A u v z J τ list P.x P.out mono H sub)

theorem MarkBounds.tests (o e : Point) (g₀ : Point.group K o) (g₁ : Point.group K e)
    (many : J.Nonempty) (same : VariesAt z J η o z)
    (ok₀ : Good.sound A p o.1) (ok₁ : Good.sound A p e.1)
    (hi₀ : g₀.val ∈ inertia o.1.val) (hi₁ : g₁.val ∈ inertia e.1.val)
    (bounds : MarkBounds U (Point.map K o g₀) (Point.map K e g₁)) :
    (C).OldSilent (Point.map K o g₀) ∧
    eval π ((C).raw (Point.map K e g₁)) {z} ∈ multiples π 2 V := by
  refine ⟨P.old map₀ div₀ (action_fixed A o ok₀ g₀ hi₀ _) bounds.old ?_ bounds.same,
    P.new map₀ div₀ many (action_fixed A e ok₁ g₁ hi₁ _) bounds.new⟩
  intro I sub
  exact same.lo I (Finset.ssubset_of_subset_of_ssubset sub (ssubset_insert P.out))
    (fun h => P.out (sub h)) g₀

end QACorner.Grid
#print axioms QACorner.Grid.precision
#print axioms QACorner.Grid.MarkBounds.of_mono
#print axioms QACorner.Grid.MarkBounds.tests
