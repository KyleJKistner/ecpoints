import MRField.Release.ScoutDualTest

/-!
# The global cup with the true finite character dual

The second local condition allows every quotient boundary. The cochain
and the roots in the conclusion are over the indicated completion. Its
coboundary is exactly the image of the given global cup.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
namespace MRScout.DualPlaces
open MRScout.Tower MRScout.Reduction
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
local notation "J" => Balanced.form A T j φ hc
variable {c d : ℕ}

def cup (bd : Tower.Bounded J c) (x : G → V) (y : G → Target J c) (g t : G) :=
  (Descend.value (quotient J c bd) r (x g)
    ((Pass.act c (Full.law A T j φ hc)).act g (y t))).toMul

def locally (bd : Tower.Bounded J c) (f : SAV.Lift k K E) (m : ℕ)
    (x : G → V) (y : G → Target J c) : Prop :=
  ∃ z : SAV.GK E → (AlgebraicClosure E)ˣ, IsLocallyConstant z ∧ (∀ g, z g ^ (p^m) = 1) ∧
    ∀ g t, z g * spin g (z t) / z (g*t) =
      Base.push f (cup A T j φ hc r bd x y (f.res g) (f.res t))

variable [NumberField K]
local notation "C" => Loss.cost p a d
local notation "W" => Target J C
local notation "D'" => parameter J C

theorem at_test (hpos : 0 < d) (ctrl : Bounds.Control A T d)
    (f : SAV.Lift k K E) (hE : Cardinal.mk E ≤ Cardinal.continuum)
    {m : ℕ} (hm : r ≤ Coeff.e p a * m)
    (x : G → V) (y : G → W)
    (hx : ∀ g, (D ^ r) (x g) = 0) (hy : ∀ g, (D' ^ r) (y g) = 0)
    (tx : x ∈ Change.test A φ hc f) (ty : DualTest.test A T j f φ hc C y) :
    locally A T j φ hc r (Balanced.bound A T j φ hc hpos ctrl) f m x y := by
  obtain ⟨u,hu⟩ := Embed.compatible f (j.restrictScalars k) hE
  let w : E →ₐ[k] ℂ := u.comp (IsScalarTower.toAlgHom k E (AlgebraicClosure E))
  let : Algebra E ℂ := w.toAlgebra
  let : IsScalarTower k E ℂ := IsScalarTower.of_algebraMap_eq (fun z => (w.commutes z).symm)
  let e : AlgebraicClosure E →ₐ[E] ℂ := ⟨u.toRingHom,fun _ => rfl⟩
  let F := Change.D A p a E
  let ψ := φ.comp f.res
  let hd := Change.local_char f φ hc
  let I := Balanced.form A T e ψ hd
  let b := Balanced.bound A T j φ hc hpos ctrl
  let b' := Balanced.bound A T e ψ hd hpos ctrl
  let ι := Transport.map A T j e f φ ψ hc hd C hu
  let X := Change.pull A p a f x
  let Y := fun g => ι (y (f.res g))
  have kv (g : SAV.GK E) : (F ^ r) (X g) = 0 := by
    change (Change.D A p a E ^ r) (Change.embed A p a f (x (f.res g))) = 0
    rw [← Base.power,hx,map_zero]
  have kw (g : SAV.GK E) : (parameter I C ^ r) (Y g) = 0 := by
    have eq := LiftGap.powers (Transport.comm A T j e f φ ψ hc hd C hu) r (y (f.res g))
    exact eq.symm.trans (by rw [hy,map_zero])
  have ry := (DualTest.iff_boundary A T j e f φ hc C hu y).mp ty
  obtain ⟨z,lc,exp,eq⟩ := DualLocal.isotropic A T e ψ hd r b' hm (x := X) (y := Y) tx ry kv kw
  refine ⟨z,lc,exp,fun g t => ?_⟩
  have k := Pass.levelled (Pass.stable C (Full.law A T j φ hc)) (f.res g) (hy (f.res t))
  rw [cup,DualBase.compatibility A T j e f φ ψ hc hd r C hu b b' _ _ (hx _) k,
    DualBase.action A T j e f φ hc C hu g]
  exact eq g t

theorem selmer (hpos : 0 < d) (ctrl : Bounds.Control A T d)
    {m : ℕ} (hm : r ≤ Coeff.e p a * m) (x : Change.selmer A φ hc r)
    (y : G → W) (hy : ∀ g, (D' ^ r) (y g) = 0)
    {L' : Type} [Field L'] [NumberField L'] [Algebra k L']
    (f : SAV.Lift k K L') (v : SAV.Place L')
    (ty : DualTest.test A T j ((v.lift k).comp f) φ hc C y) :
    locally A T j φ hc r (Balanced.bound A T j φ hc hpos ctrl)
      ((v.lift k).comp f) m x.val.val y :=
  at_test A T j φ hc r hpos ctrl _ (Embed.place v) hm _ _
    ((Change.selmer_iff A φ hc x.val r).mp x.property) hy (x.val.property.2 L' f v) ty

theorem projected (hpos : 0 < d) (ctrl : Bounds.Control A T d)
    {m : ℕ} (hm : r ≤ Coeff.e p a * m) (x : Change.selmer A φ hc r)
    (y : Change.allowed A φ⁻¹ (Reflect.locally φ hc))
    (hy : ∀ g, (D ^ r) (y.val g) ∈ rad J C)
    {L' : Type} [Field L'] [NumberField L'] [Algebra k L']
    (f : SAV.Lift k K L') (v : SAV.Place L') :
    locally A T j φ hc r (Balanced.bound A T j φ hc hpos ctrl)
      ((v.lift k).comp f) m x.val.val (fun g => project J C (y.val g)) := by
  apply selmer A T j φ hc r hpos ctrl hm x _ _ f v
    (DualTest.from_host A T j _ φ hc C y.val (y.property.2 L' f v))
  intro g
  let q := quotient J C (Balanced.bound A T j φ hc hpos ctrl)
  exact (Reduction.powers q r (y.val g)).symm.trans ((Reduction.killed q _).mpr (hy g))

end MRScout.DualPlaces
#print axioms MRScout.DualPlaces.selmer
#print axioms MRScout.DualPlaces.projected
