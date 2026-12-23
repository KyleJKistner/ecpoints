import MRField.Release.ScoutBase

/-!
# A primitive for the restriction of the global cup

These statements use the host test and Selmer subgroups, the fixed
global theta frame and the actual restriction on both coefficients and
Galois elements. No complex embedding at a completion occurs in the result.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6700
namespace MRScout.Places
open MRField Orbit MRScout.Normal MRScout.Abelian
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open OAI.NumberTheory.Transcendence.Arith.CentralLift
open scoped Classical
variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ]
    (A : SAV.AbVar k) {L : (group A).alg.X.Line}
    (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
    (j : AlgebraicClosure K →ₐ[K] ℂ)
    {p a : ℕ} [hp : Fact p.Prime] (φ : SAV.GK K →* Indices p a)
    (hc : IsLocallyConstant φ) (r : ℕ)
local notation "V" => Change.fibre A p a K
local notation "D" => Change.D A p a K
local notation "G" => SAV.GK K
local notation "τ" => Change.model A φ hc

def cup (x y : G → V) (g t : G) :=
  (Correct.value A T j φ hc r (x g) ((τ).act g (y t))).toMul

def locally (f : SAV.Lift k K E) (m : ℕ) (x y : G → V) : Prop :=
  ∃ c : SAV.GK E → (AlgebraicClosure E)ˣ, IsLocallyConstant c ∧ (∀ g, c g ^ (p^m) = 1) ∧
    ∀ g t, c g * spin g (c t) / c (g*t) =
      Base.push f (cup A T j φ hc r x y (f.res g) (f.res t))

variable [NumberField K]

theorem at_test (f : SAV.Lift k K E) (hE : Cardinal.mk E ≤ Cardinal.continuum)
    {m : ℕ} (hm : r ≤ Coeff.e p a * m)
    (x y : G → V) (hx : ∀ g, (D ^ r) (x g) = 0) (hy : ∀ g, (D ^ r) (y g) = 0)
    (tx : x ∈ Change.test A φ hc f) (ty : y ∈ Change.test A φ hc f) :
    locally A T j φ hc r f m x y := by
  obtain ⟨u,hu⟩ := Embed.compatible f (j.restrictScalars k) hE
  let w : E →ₐ[k] ℂ := u.comp (IsScalarTower.toAlgHom k E (AlgebraicClosure E))
  let : Algebra E ℂ := w.toAlgebra
  let : IsScalarTower k E ℂ := IsScalarTower.of_algebraMap_eq (fun z => (w.commutes z).symm)
  let e : AlgebraicClosure E →ₐ[E] ℂ := ⟨u.toRingHom,fun _ => rfl⟩
  let F := Change.D A p a E
  let ψ := φ.comp f.res
  let hd := Change.local_char f φ hc
  have pk (z : G → V) (hz : ∀ g, (D ^ r) (z g) = 0) (g : SAV.GK E) :
      (F ^ r) (Change.pull A p a f z g) = 0 := by
    change (Change.D A p a E ^ r) (Change.embed A p a f (z (f.res g))) = 0
    rw [← Base.power,hz,map_zero]
  obtain ⟨c,lc,ex,eq⟩ := Loss.roots A T e ψ hd r hm tx ty (pk _ hx) (pk _ hy)
  refine ⟨c,lc,ex,?_⟩
  intro g t
  have hs := (Orbit.ramified p a (pointAction A K) φ hc).stable.pow r
  have hy' : (D ^ r) ((τ).act (f.res g) (y (f.res t))) = 0 := by
    rw [← MRField.end_mul,(hs (f.res g)).symm.eq,MRField.end_mul,hy,map_zero]
  rw [cup,Base.value A T j e f φ ψ hc hd r hu _ _ (hx _) hy',Change.map_action]
  exact eq g t

theorem selmer {m : ℕ} (hm : r ≤ Coeff.e p a * m)
    (x y : Change.selmer A φ hc r)
    {J : Type} [Field J] [NumberField J] [Algebra k J]
    (f : SAV.Lift k K J) (v : SAV.Place J) :
    locally A T j φ hc r ((v.lift k).comp f) m x.val.val y.val.val :=
  at_test A T j φ hc r _ (Embed.place v) hm _ _
    ((Change.selmer_iff A φ hc x.val r).mp x.property)
    ((Change.selmer_iff A φ hc y.val r).mp y.property)
    (x.val.property.2 J f v) (y.val.property.2 J f v)

end MRScout.Places
#print axioms MRScout.Places.at_test
#print axioms MRScout.Places.selmer
