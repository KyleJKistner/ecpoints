import MRField.Release.ScoutLatSummand
import MRField.Release.ScoutFiniteCup

/-!
# Push only the ambient point pairing to a completion

We keep both coefficient modules, their actions and the radical over
the global field. The tests use ordinary local geometric points after
applying the two return maps to pointwise lifts of finite cochains.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8600
namespace MRScout.Lattice.Place
open MRField Orbit MRScout.Normal MRScout.Abelian MRScout.Tower MRScout.Reduction
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open OAI.NumberTheory.Transcendence.Arith.CentralLift
open scoped Classical
variable {k K : Type} [Field k] [Field K] [NumberField K] [Algebra k K] [Algebra k ℂ]
  [Algebra K ℂ] [IsScalarTower k K ℂ] (A : SAV.AbVar k)
  {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
  (j : AlgebraicClosure K →ₐ[K] ℂ) {p a : ℕ} [hp : Fact p.Prime]
  (φ : SAV.GK K →* Indices p a) (hc : IsLocallyConstant φ) (r : ℕ)
local notation "G" => SAV.GK K
local notation "U" => (AlgebraicClosure K)ˣ
local notation "P" => A.Point (AlgebraicClosure K)
local notation "τ" => twist (LastStep p a) (pointAction A K) φ hc
local notation "σ" => twist (LastStep p a) (pointAction A K) φ⁻¹ (Reflect.locally φ hc)
local notation "J" => Balanced.form A T j φ hc
local notation "D" => Orbit.delta p a P
local notation "j₀" => AddSubgroup.subtype (AddCommGroup.primaryComponent (Points p a P) p)
local notation "r₀" => Orbit.ramified p a (pointAction A K) φ hc
local notation "J₀" => Primary.form r₀ J
variable {l t d : ℕ} (hd : 0 < d) (ctrl : Bounds.Control A T d)
local notation "r₁" => Orbit.ramified p a (pointAction A K) φ⁻¹ (Reflect.locally φ hc)
local notation "base" => Full.law A T j φ hc
local notation "bd" => Balanced.bound A T j φ hc hd ctrl
local notation "b" => Loss.cost p a d + l + t
variable {M : Type} [AddCommGroup M] {E : AddMonoid.End M}
  (Q : Primary.Frame (Orbit.ramified p a (pointAction A K) φ hc)
    (twist (LastStep p a) (pointAction A K) φ⁻¹ (Reflect.locally φ hc))
    (Balanced.form A T j φ hc) E l t)
local notation "F" => parameter (Primary.Frame.pairing Q) b
local notation "Y" => Target (Primary.Frame.pairing Q) b
local notation "f" => Primary.Frame.cover Q bd
local notation "cov" => Primary.Frame.law Q base
local notation "τ₂" => Pass.act b cov
variable {B : Type} [Field B] [Algebra k B] (w : SAV.Lift k K B)
local notation "ψ" => φ.comp w.res
local notation "hψ" => Change.local_char w φ hc
local notation "τ₀" => Change.model A ψ hψ
local notation "σ₀" => Change.model A (ψ)⁻¹ (Reflect.locally ψ hψ)
local notation "ι" => Change.embed A p a w

def first (x : G → M) : Prop :=
  Test τ₀ (E^b) ((ι).comp ((j₀).comp Q.one.back)) (fun g => x (w.res g))

def second (y : G → Y) : Prop :=
  Test σ₀ (f).q ((ι).comp ((j₀).comp Q.two.back)) (fun g => y (w.res g))

def scalar (x : G → M) (y : G → Y) (g t : G) : U :=
  (Descend.value f r (x g) ((τ₂).act g (y t))).toMul

theorem on_lift (hB : Cardinal.mk B ≤ Cardinal.continuum)
    (x : G → M) (y : G → Y)
    (hx : ∀ g, (E^r) (x g) = 0) (hy : ∀ g, (F^r) (y g) = 0)
    (tx : first A T j φ hc (d := d) Q w x)
    (ty : second A T j φ hc hd ctrl Q w y) :
    Across.test w (scalar A T j φ hc r hd ctrl Q x y) := by
  obtain ⟨u,hu⟩ := Embed.compatible w (j.restrictScalars k) hB
  let v : B →ₐ[k] ℂ := u.comp (IsScalarTower.toAlgHom k B (AlgebraicClosure B))
  let : Algebra B ℂ := v.toAlgebra
  let : IsScalarTower k B ℂ := IsScalarTower.of_algebraMap_eq (fun z => (v.commutes z).symm)
  let e : AlgebraicClosure B →ₐ[B] ℂ := ⟨u.toRingHom,fun _ => rfl⟩
  obtain ⟨x₀,hx₀⟩ := tx
  obtain ⟨y₀,hy₀⟩ := ty
  choose xv ax bx using hx₀
  choose yv ay by' using hy₀
  let X := fun g => j₀ (Q.one.back (xv g))
  let Z := fun g => j₀ (Q.two.back (yv g))
  have kx (g : SAV.GK B) : (D^(r+b)) (X g) = 0 :=
    (Primary.killed p).mp (Q.one.upper (Descend.lifted (hx _) (ax g)))
  have ky (g : SAV.GK B) : (D^(r+b)) (Z g) = 0 :=
    (Primary.killed p).mp (Q.two.upper (high f (by rw [ay];exact hy _)))
  have lx (g : SAV.GK B) : (Change.D A p a B ^ (r+b)) (ι (X g)) = 0 := by
    rw [← Base.power,kx,map_zero]
  have ly (g : SAV.GK B) : (Change.D A p a B ^ (r+b)) (ι (Z g)) = 0 := by
    rw [← Base.power,ky,map_zero]
  have ex : (τ₀).boundary x₀ = fun g => ι (X g) := funext fun g => (bx g).symm
  have ey : (σ₀).boundary y₀ = fun g => ι (Z g) := funext fun g => (by' g).symm
  obtain ⟨z,lc,eq⟩ := DualLocal.original A T e ψ hψ (r+b) ⟨x₀,ex⟩ ⟨y₀,ey⟩ lx ly
  refine ⟨z,lc,fun g t' => ?_⟩
  have eqy : (f).q (Q.act₂.act (w.res g) (yv t')) = (τ₂).act (w.res g) (y (w.res t')) :=
    congrArg ((τ₂).act (w.res g)) (ay t')
  have k := Pass.levelled (Pass.stable b cov) (w.res g) (hy (w.res t'))
  change z g * spin g (z t') / z (g*t') = Base.push w
    (Descend.value f r (x (w.res g)) ((τ₂).act (w.res g) (y (w.res t')))).toMul
  rw [Descend.evaluate f _ _ (hx (w.res g)) k (xv g) _ (ax g) eqy]
  change _ = Base.push w ((J).b (r+b) (X g)
    (j₀ (Q.two.back (Q.act₂.act (w.res g) (yv t'))))).toMul
  rw [Q.right.back]
  change _ = Base.push w ((J).b (r+b) (X g) ((σ).act (w.res g) (Z t'))).toMul
  rw [Transport.balanced A T j e w φ ψ hc hψ (r+b) hu _ _
    (kx g) (Pass.levelled (base).right _ (ky t'))]
  have ea : ι ((σ).act (w.res g) (Z t')) = (σ₀).act g (ι (Z t')) :=
    Change.map_action A w φ⁻¹ (Reflect.locally φ hc) g (Z t')
  rw [ea]
  exact eq g t'

end MRScout.Lattice.Place
#print axioms MRScout.Lattice.Place.on_lift
