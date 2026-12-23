import MRField.Release.QACornerRetwist
import MRField.Release.QACornerSides

/-!
# Residual orthogonality with a different local character

Keep the global cover and its upper action. At the chosen completion
take the two boundary witnesses for a second character and its inverse.
Transport uses the original balanced pairing. The lift in the second
variable is translated before returning to the ambient group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7800000
set_option maxRecDepth 12500
namespace QACorner.Lattice
open MRScout MRScout.Lattice
open MRField Orbit MRScout.Normal MRScout.Abelian MRScout.Tower MRScout.Reduction
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open OAI.NumberTheory.Transcendence.Arith.CentralLift
open scoped Classical
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (A : SAV.AbVar K)
  {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap K ℂ)) L)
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
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
variable {ℓ : ℕ} [Fact ℓ.Prime] (i : qbar →+* Qpbar ℓ)
local notation "K₀" => Arch.number K
local notation "v" => PlaceMap.place K₀ i
local notation "w" => completion K K i
local notation "H" => Pass.stable b cov
local notation "L₀" => Pass.Law.left cov

local notation "π" => Coeff.pi p a
local notation "inv" => Reflect.locally φ hc
local notation "power" => powered (Family.onto (Primary.Frame.pairing Q)) b
local notation "quot" => radical (Primary.Frame.pairing Q) b
local notation "left" => Scale.comp (Primary.Frame.one Q) power
local notation "right" => Scale.comp (Primary.Frame.two Q) quot
local notation "ret₁" => LocalRule.Returns (Kummer.rule A φ hc (point i)) p
  (AddMonoidHom.comp (Scale.back (Primary.Frame.one Q)) (Scale.out (Primary.Frame.one Q)))
local notation "ret₂" => LocalRule.Returns (Kummer.rule A φ⁻¹ inv (point i)) p
  (AddMonoidHom.comp (Scale.back (Primary.Frame.two Q)) (Scale.out (Primary.Frame.two Q)))

variable (θ : SAV.GK K →* Indices p a) (ht : IsLocallyConstant θ)
local notation "opp" => Reflect.locally θ ht
local notation "ψ" => θ.comp (SAV.Lift.res w)
local notation "hψ" => Change.local_char w θ ht
local notation "τ₀" => Change.model A ψ hψ
local notation "σ₀" => Change.model A (ψ)⁻¹ (Reflect.locally ψ hψ)
local notation "σ₁" => Change.model A θ⁻¹ opp
local notation "α₂" => Retwist.action (Primary.Frame.right Q) θ⁻¹ opp
local notation "top" => Change.embed A p a w
local notation "test₁" => Kummer.witness A θ ht i 1 (E^b)
  (AddMonoidHom.comp j₀ (Scale.back (Primary.Frame.one Q)))
local notation "test₂" => Kummer.witness A θ⁻¹ opp i 1 (Cover.q f)
  (AddMonoidHom.comp j₀ (Scale.back (Primary.Frame.two Q)))

theorem mixed : Projection.FiniteCup («H» := H) f i 1 test₁ test₂ := by
  intro x y tx ty
  apply completion_test K K i
  let := Selected.scalars K K
  let B := SAV.Place.Completion v
  obtain ⟨emb,he⟩ := Embed.compatible w (j.restrictScalars K) (Embed.place v)
  let c : B →ₐ[K] ℂ := emb.comp (IsScalarTower.toAlgHom K B (AlgebraicClosure B))
  let : Algebra B ℂ := c.toAlgebra
  let : IsScalarTower K B ℂ := IsScalarTower.of_algebraMap_eq (fun z => (c.commutes z).symm)
  let e : AlgebraicClosure B →ₐ[B] ℂ := ⟨emb.toRingHom,fun _ => rfl⟩
  obtain ⟨x₀,hx₀⟩ := tx
  obtain ⟨y₀,hy₀⟩ := ty
  choose xv ax bx using hx₀
  choose yv ay by' using hy₀
  let X := fun g => j₀ (Q.one.back (xv g))
  let Z := fun g => j₀ (Q.two.back (yv g))
  have kx (g : SAV.GK B) : (D^(1+b)) (X g) = 0 :=
    (Primary.killed p).mp (Q.one.upper (Descend.lifted (x ((w).res g)).property (ax g)))
  have ky (g : SAV.GK B) : (D^(1+b)) (Z g) = 0 :=
    (Primary.killed p).mp (Q.two.upper (MRScout.Reduction.high f
      (by rw [ay]; exact (y ((w).res g)).property)))
  have lx (g : SAV.GK B) : (Change.D A p a B ^ (1+b)) (top (X g)) = 0 := by
    rw [← Base.power,kx,map_zero]
  have ly (g : SAV.GK B) : (Change.D A p a B ^ (1+b)) (top (Z g)) = 0 := by
    rw [← Base.power,ky,map_zero]
  have ex : (τ₀).boundary x₀ = fun g => top (X g) := funext fun g => (bx g).symm
  have ey : (σ₀).boundary y₀ = fun g => top (Z g) := funext fun g => (by' g).symm
  obtain ⟨z,lc,eq⟩ := DualLocal.original A T e ψ hψ (1+b) ⟨x₀,ex⟩ ⟨y₀,ey⟩ lx ly
  refine ⟨z,lc,fun g t' => ?_⟩
  let g' := (w).res g
  let t'' := (w).res t'
  have k : (F^1) ((f).q (yv t')) = 0 := by rw [ay]; exact (y t'').property
  have eqy : (f).q ((α₂).act g' (yv t')) = (τ₂).act g' (y t'').val :=
    (Retwist.residual_lift Q.right θ⁻¹ opp (radical_carries cov b) H g' (yv t') k).trans
      (congrArg ((τ₂).act g') (ay t'))
  have bound := Pass.levelled H g' (show (F^1) (y t'').val = 0 from (y t'').property)
  change z g * spin g (z t') / z (g*t') = Base.push w
    (Descend.value f 1 (x g').val ((τ₂).act g' (y t'').val)).toMul
  rw [Descend.evaluate f _ _ (x g').property bound (xv g) _ (ax g) eqy]
  change _ = Base.push w ((J).b (1+b) (X g)
    (j₀ (Q.two.back ((α₂).act g' (yv t'))))).toMul
  rw [(Retwist.carries Q.right θ⁻¹ opp).back]
  change _ = Base.push w ((J).b (1+b) (X g) ((σ₁).act g' (Z t'))).toMul
  have stable := (Orbit.ramified p a (pointAction A K) θ⁻¹ opp).stable
  rw [Transport.balanced A T j e w φ ψ hc hψ (1+b) he _ _
    (kx g) (Pass.levelled stable _ (ky t'))]
  have ea : top ((σ₁).act g' (Z t')) = (σ₀).act g (top (Z t')) :=
    Change.map_action A w θ⁻¹ opp g (Z t')
  rw [ea]
  exact eq g t'

end QACorner.Lattice
#print axioms QACorner.Lattice.mixed
