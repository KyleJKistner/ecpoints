import MRField.Release.ScoutLocal
import MRField.Release.ScoutPair
import MRField.Divide

/-!
# Corrected orthogonality on the actual parameter kernel

The two division maps have different exponents. Allow a geometric
primitive in the full trace kernel, even at bad reduction and above p.
The answer is a continuous cochain of roots, in the original exponent
of the first cocycle whenever that exponent is provided.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
namespace MRScout.Correct
open MRField Orbit MRScout.Normal MRScout.Abelian
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open Arith.CentralLift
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

def data : Level τ r := by
  letI : CharZero k := (algebraMap k ℂ).charZero
  exact Classical.choice (prepare (Orbit.ramified p a (pointAction A K) φ hc)
    (fun n hn => Orbit.divide (LastStep p a) n
      (SAV.PowAPI.surj A (AlgebraicClosure K) hn)) r)

def scalar (n : ℕ) (x y : P) : Additive U := Additive.ofMul (Local.weil A T j n x y)

theorem form (n : ℕ) : Form n (scalar A T j n) :=
  comm_form (ThetaField.factor j A T n)

def value (x y : V) : Additive U :=
  pair (data A φ hc r) (scalar A T j N) x y

theorem bilinear : ∃ c : level D r →+ level D r →+ Additive U,
    ∀ x y, c x y = value A T j φ hc r x.val y.val :=
  Normal.bilinear _ (form A T j N)

theorem evaluate (x y : V) (hx : (D ^ r) x = 0) (hy : (D ^ r) y = 0)
    (u v : V) (hu : (data A φ hc r).one.H u = x) (hv : B v = y) :
    (value A T j φ hc r x y).toMul =
      ∏ i, Local.weil A T j N (u.val i) (v.val i) := by
  rw [value,Normal.evaluate _ (form A T j N) x y hx hy u v hu hv]
  rfl

theorem exponent (x y : V) (hx : (D ^ r) x = 0) (hy : (D ^ r) y = 0)
    {d : ℕ} (hd : d • x = 0) :
    (value A T j φ hc r x y).toMul ^ d = 1 :=
  congrArg Additive.toMul (Normal.exponent (data A φ hc r) (form A T j N) x y hx hy hd)

theorem primitive {x y : G → V}
    (xa : ∃ t, (τ).boundary t = x) (yb : ∃ t, (τ).boundary t = y)
    (hx : ∀ g, (D ^ r) (x g) = 0) (hy : ∀ g, (D ^ r) (y g) = 0) :
    ∃ c : G → U, IsLocallyConstant c ∧ ∀ g u, c g * spin g (c u) / c (g*u) =
      (value A T j φ hc r (x g) ((τ).act g (y u))).toMul := by
  let : CharZero K := (algebraMap K ℂ).charZero
  let l := data A φ hc r
  obtain ⟨v,rfl⟩ := xa
  obtain ⟨w,rfl⟩ := yb
  obtain ⟨u,hu⟩ := l.one.onto v
  obtain ⟨z,hz⟩ := l.two w
  have bst : (τ).stable B := block_stable p a (pointAction A K) φ hc
  have ex (g : G) : l.one.H ((τ).boundary u g) = (τ).boundary v g := by
    rw [← DiscreteAction.boundary_map τ l.one.stable,hu]
  have ey (g : G) : B ((τ).boundary z g) = (τ).boundary w g := by
    rw [← DiscreteAction.boundary_map τ bst,hz]
  have xu (g : G) : N • (τ).boundary u g = 0 :=
    first_kill l.one _ (by rw [ex,hx])
  have yz (g : G) : N • (τ).boundary z g = 0 :=
    second_kill _ (by rw [ey]; exact l.kill _ (hy g))
  obtain ⟨c,lc,_,eq⟩ := Local.isotropic A T j (LastStep p a) φ hc
    (pow_pos hp.out.pos (r+1)) ((τ).boundary u) ((τ).boundary z) ⟨_,rfl⟩ ⟨_,rfl⟩ xu yz
  refine ⟨c,lc,fun g t => ?_⟩
  have st := (Orbit.ramified p a (pointAction A K) φ hc).stable.pow r
  have ky : (D ^ r) ((τ).act g ((τ).boundary w t)) = 0 := by
    rw [← MRField.end_mul,(st g).symm.eq,MRField.end_mul,hy,map_zero]
  have ec : B ((τ).act g ((τ).boundary z t)) = (τ).act g ((τ).boundary w t) := by
    rw [← MRField.end_mul,(bst g).symm.eq,MRField.end_mul,ey]
  rw [evaluate A T j φ hc r _ _ (hx g) ky _ _ (ex g) ec]
  exact eq g t

theorem at_exponent {x y : G → V}
    (xa : ∃ t, (τ).boundary t = x) (yb : ∃ t, (τ).boundary t = y)
    (hx : ∀ g, (D ^ r) (x g) = 0) (hy : ∀ g, (D ^ r) (y g) = 0)
    {d : ℕ} (hd : 0 < d) (bound : ∀ g, d • x g = 0) :
    ∃ c : G → U, IsLocallyConstant c ∧ (∀ g, c g ^ d = 1) ∧
      ∀ g u, c g * spin g (c u) / c (g*u) =
        (value A T j φ hc r (x g) ((τ).act g (y u))).toMul := by
  let : CharZero K := (algebraMap K ℂ).charZero
  obtain ⟨c,lc,eq⟩ := primitive A T j φ hc r xa yb hx hy
  refine Roots.normalize hd c lc _ eq (fun g u => exponent A T j φ hc r _ _ (hx g) ?_ (bound g))
  have st := (Orbit.ramified p a (pointAction A K) φ hc).stable.pow r
  rw [← MRField.end_mul,(st g).symm.eq,MRField.end_mul,hy,map_zero]

theorem isotropic {x y : G → V}
    (xa : ∃ t, (τ).boundary t = x) (yb : ∃ t, (τ).boundary t = y)
    (hx : ∀ g, (D ^ r) (x g) = 0) (hy : ∀ g, (D ^ r) (y g) = 0) :
    ∃ c : G → U, IsLocallyConstant c ∧ (∀ g, c g ^ (p^r) = 1) ∧
      ∀ g u, c g * spin g (c u) / c (g*u) =
        (value A T j φ hc r (x g) ((τ).act g (y u))).toMul :=
  at_exponent A T j φ hc r xa yb hx hy (pow_pos hp.out.pos r)
    (fun g => (data A φ hc r).kill _ (hx g))

end MRScout.Correct
#print axioms MRScout.Correct.data
#print axioms MRScout.Correct.bilinear
#print axioms MRScout.Correct.evaluate
#print axioms MRScout.Correct.isotropic
