import MRField.Release.ScoutCup
import MRField.Parameter

/-!
# A continuous root-valued primitive on the MRField local model

The input witnesses are precisely membership in the range of boundary
on the geometric point module. The trace equation is retained. The output
uses the product form on the tuple, with no assumption of perfection.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace MRScout.Local
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open Arith.CentralLift MRScout.Abelian
open OAI.NumberTheory.Transcendence.Analytic
open MRField Orbit
open scoped Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize
variable {k : Type} [Field k] [Algebra k ℂ] (A : SAV.AbVar k)
    {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
local notation "s" => Sp.pt (algebraMap k ℂ)

theorem positive :
    ∃ (L : (group A).alg.X.Line) (T : (group A).Theta s L) (p : T.Positive),
      (T.riemann (abVar A) p).Weil ∧ (T.riemann (abVar A) p).ratForm.Nondegenerate := by
  let : AppellTheory := @AppellTheory.assemblyStep MRScout.Analytic.exponential
  obtain ⟨L,T,p⟩ := AGp.exists_positive (abVar A) s
  exact ⟨L,T,p,T.weil (abVar A) p, Riemann.ratForm_nondegenerate _ (abVar A)⟩

variable {K : Type} [Field K] [Algebra k K] [Algebra K ℂ] [IsScalarTower k K ℂ]
  (j : AlgebraicClosure K →ₐ[K] ℂ) {n : ℕ}
local notation "U" => (AlgebraicClosure K)ˣ
local notation "G" => SAV.GK K
local notation "P" => A.Point (AlgebraicClosure K)

def weil (n : ℕ) (x y : P) : U :=
  Central.comm (ThetaField.value j A T n) x y

theorem formula (p : T.Positive) (hn : 0 < n) (x y : P) (v w : (group A).lattice s)
    (hv : ThetaField.point j A x = divide n v)
    (hw : ThetaField.point j A y = divide n w)
    (hx : n • x = 0) (hy : n • y = 0) :
    j (weil A T j n x y).val = (T.riemann (abVar A) p).cyclo n v w := by
  change (ThetaField.push j (weil A T j n x y)).val = _
  rw [weil,Central.comm,map_div,ThetaField.realize j A T _ _ hy,
    ThetaField.realize j A T _ _ hx,hv,hw]
  exact MRScout.Theta.pairing (abVar A) T p hn v w

variable [CharZero K] {C : Type} [CommGroup C] [Fintype C]
    (H : Subgroup C) (φ : SAV.GK K →* C) (hc : IsLocallyConstant φ)

theorem isotropic (hn : 0 < n) (x y : G → integral H P)
    (xa : ∃ a, (twist H (pointAction A K) φ hc).boundary a = x)
    (yb : ∃ b, (twist H (pointAction A K) φ hc).boundary b = y)
    (hx : ∀ g, n • x g = 0) (hy : ∀ g, n • y g = 0) :
    ∃ c : G → U, IsLocallyConstant c ∧ (∀ g, c g ^ n = 1) ∧
      ∀ g u, c g * spin g (c u) / c (g*u) =
        ∏ i, weil A T j n ((x g).val i) (A.act g ((y u).val ((φ g)⁻¹ * i))) := by
  obtain ⟨a,rfl⟩ := xa
  obtain ⟨b,rfl⟩ := yb
  let σ : G → Equiv.Perm C := fun g => Equiv.mulLeft (φ g)⁻¹
  let τ := twist H (pointAction A K) φ hc
  let row (v : integral H P) (g : G) := (τ.boundary v g).val
  have first (v : integral H P) : IsLocallyConstant (row v) :=
    (τ.boundary_crossed v).1.comp Subtype.val
  have add (v : integral H P) (g : G) :
      Cup.shift A.act σ g v.val = v.val + row v g := by
    funext i
    change A.act g (v.val ((φ g)⁻¹ * i)) =
      v.val i + (A.act g (v.val ((φ g)⁻¹ * i)) - v.val i)
    abel
  refine Cup.isotropic (σ := σ) hn (ThetaField.factor j A T n)
    (ThetaField.equivariant j A T) (ThetaField.killed j A T) A.act_mul ?_
    (first a) (first b) (fun g => congrArg Subtype.val (hx g))
    (fun g => congrArg Subtype.val (hy g)) (add a) (add b)
  intro g u i
  change (φ (g*u))⁻¹ * i = (φ u)⁻¹ * ((φ g)⁻¹ * i)
  rw [map_mul,mul_inv_rev,mul_assoc]

theorem parameter {p a : ℕ} [hp : Fact p.Prime]
    (φ : G →* Indices p a) (hc : IsLocallyConstant φ) (r : ℕ)
    (x y : G → Points p a P)
    (xa : ∃ t, (twist (LastStep p a) (pointAction A K) φ hc).boundary t = x)
    (yb : ∃ t, (twist (LastStep p a) (pointAction A K) φ hc).boundary t = y)
    (hx : ∀ g, (delta p a P ^ r) (x g) = 0) (hy : ∀ g, (delta p a P ^ r) (y g) = 0) :
    ∃ c : G → U, IsLocallyConstant c ∧ (∀ g, c g ^ (p^r) = 1) ∧
      ∀ g u, c g * spin g (c u) / c (g*u) =
        ∏ i, weil A T j (p^r) ((x g).val i) (A.act g ((y u).val ((φ g)⁻¹ * i))) := by
  have h := Orbit.ramified p a (pointAction A K) φ hc
  exact isotropic A T j (LastStep p a) φ hc (pow_pos hp.out.pos r) x y xa yb
    (fun g => h.killed (hx g)) (fun g => h.killed (hy g))

end MRScout.Local
#print axioms MRScout.Local.positive
#print axioms MRScout.Local.formula
#print axioms MRScout.Local.isotropic
#print axioms MRScout.Local.parameter
