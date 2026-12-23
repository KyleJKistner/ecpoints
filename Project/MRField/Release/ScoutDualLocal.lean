import MRField.Release.ScoutFullDual

/-!
# Local orthogonality for the perfect pairing

Lift the two boundary witnesses, one through the parameter and the
other through the finite quotient. Their coboundaries are the needed
higher representatives, and one normalization restores the output order.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6600
namespace MRScout.DualLocal
open MRField Orbit MRScout.Normal MRScout.Abelian MRScout.Tower MRScout.Reduction
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open OAI.NumberTheory.Transcendence.Arith.CentralLift
open scoped Classical
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]
  [Algebra K ℂ] [IsScalarTower k K ℂ] (A : SAV.AbVar k)
  {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
  (j : AlgebraicClosure K →ₐ[K] ℂ) {p a : ℕ} [hp : Fact p.Prime]
  (φ : SAV.GK K →* Indices p a) (hc : IsLocallyConstant φ) (r : ℕ)
local notation "G" => SAV.GK K
local notation "U" => (AlgebraicClosure K)ˣ
local notation "P" => A.Point (AlgebraicClosure K)
local notation "V" => Points p a P
local notation "D" => delta p a P
local notation "B" => block p a P
local notation "N" => p^(r+1)
local notation "τ" => twist (LastStep p a) (pointAction A K) φ hc
local notation "σ" => twist (LastStep p a) (pointAction A K) φ⁻¹ (Reflect.locally φ hc)
local notation "L₀" => Balanced.form A T j φ hc

theorem original {x y : G → V}
    (xa : ∃ t, (τ).boundary t = x) (yb : ∃ t, (σ).boundary t = y)
    (hx : ∀ g, (D ^ r) (x g) = 0) (hy : ∀ g, (D ^ r) (y g) = 0) :
    ∃ z : G → U, IsLocallyConstant z ∧ ∀ g u, z g * spin g (z u) / z (g*u) =
      ((L₀).b r (x g) ((σ).act g (y u))).toMul := by
  obtain ⟨w,rfl⟩ := yb
  have he : ∃ v, (τ).boundary v = fun g => Reflect.rev ((σ).boundary w g) :=
    ⟨Reflect.rev w,funext fun g => (Reflect.boundary (pointAction A K) φ hc g w).symm⟩
  obtain ⟨z,lc,eq⟩ := Correct.primitive A T j φ hc r xa he hx
    (fun g => Reflect.killed _ (hy g))
  refine ⟨z,lc,fun g u => ?_⟩
  change _ = (Correct.value A T j φ hc r (x g) (Reflect.rev ((σ).act g ((σ).boundary w u)))).toMul
  rw [Reflect.action (pointAction A K) φ hc]
  exact eq g u

variable {c : ℕ}
local notation "F" => parameter L₀ c
local notation "W" => Target L₀ c
local notation "ς" => Pass.act c (Full.law A T j φ hc)

theorem primitive (bd : Tower.Bounded L₀ c) {x : G → V} {y : G → W}
    (xa : ∃ t, (τ).boundary t = x) (yb : ∃ t, (ς).boundary t = y)
    (hx : ∀ g, (D ^ r) (x g) = 0) (hy : ∀ g, (F ^ r) (y g) = 0) :
    ∃ z : G → U, IsLocallyConstant z ∧ ∀ g u, z g * spin g (z u) / z (g*u) =
      (Descend.value (quotient L₀ c bd) r (x g) ((ς).act g (y u))).toMul := by
  let f := quotient L₀ c bd
  let law := Full.law A T j φ hc
  obtain ⟨a₀,rfl⟩ := xa
  obtain ⟨b₀,rfl⟩ := yb
  obtain ⟨w,hw⟩ := level.surj D c (L₀).onto a₀
  obtain ⟨v,hv⟩ := f.onto b₀
  let X := (τ).boundary w
  let Y := (σ).boundary v
  have ex (g : G) : (D^c) (X g) = (τ).boundary a₀ g :=
    ((τ).boundary_map (law.left.pow c) w g).symm.trans (by rw [hw])
  have ey (g : G) : f.q (Y g) = (ς).boundary b₀ g :=
    (Pass.boundary c law g v).symm.trans (by rw [← hv];rfl)
  have kx (g : G) : (D^(r+c)) (X g) = 0 := Descend.lifted (hx g) (ex g)
  have ky (g : G) : (D^(r+c)) (Y g) = 0 := high f (by rw [ey];exact hy g)
  obtain ⟨z,lc,eq⟩ := original A T j φ hc (r+c) ⟨w,rfl⟩ ⟨v,rfl⟩ kx ky
  refine ⟨z,lc,fun g u => ?_⟩
  have ea : f.q ((σ).act g (Y u)) = (ς).act g ((ς).boundary b₀ u) :=
    congrArg ((ς).act g) (ey u)
  have k := Pass.levelled (Pass.stable c law) g (hy u)
  exact (eq g u).trans (congrArg Additive.toMul
    (Descend.evaluate f _ _ (hx g) k (X g) _ (ex g) ea).symm)

theorem isotropic (bd : Tower.Bounded L₀ c) {m : ℕ} (hm : r ≤ Coeff.e p a * m)
    {x : G → V} {y : G → W}
    (xa : ∃ t, (τ).boundary t = x) (yb : ∃ t, (ς).boundary t = y)
    (hx : ∀ g, (D ^ r) (x g) = 0) (hy : ∀ g, (F ^ r) (y g) = 0) :
    ∃ z : G → U, IsLocallyConstant z ∧ (∀ g, z g ^ (p^m) = 1) ∧
      ∀ g u, z g * spin g (z u) / z (g*u) =
        (Descend.value (quotient L₀ c bd) r (x g) ((ς).act g (y u))).toMul := by
  let : CharZero K := (algebraMap K ℂ).charZero
  obtain ⟨z,lc,eq⟩ := primitive A T j φ hc r bd xa yb hx hy
  exact Roots.normalize (pow_pos hp.out.pos m) z lc _ eq (fun g u =>
    Full.exponent A T j φ hc r bd _ _ (hx g)
      (Pass.levelled (Pass.stable c (Full.law A T j φ hc)) g (hy u)) hm)

end MRScout.DualLocal
#print axioms MRScout.DualLocal.isotropic
