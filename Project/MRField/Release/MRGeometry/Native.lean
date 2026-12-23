import MRField.Release.MRGeometry.FreeBasis
import MRField.Release.MRGeometry.Span
import MRField.Release.MRGeometry.Points
import MRField.Release.MRGeometry.FiberMatrix

/-! # Obtain an unnormalized Tate comparison from Xu's fiber comparison -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 8750
set_option synthInstance.maxHeartbeats 165000
namespace MRGeometry.Native
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Module Matrix Groups RSys MumfordTate Deep MRScout.Abelian MRScout.Fields QADuality
open scoped OAI.NumberTheory.Transcendence.MumfordTate Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Fields.alg
variable {K : IntermediateField ℚ ℂ} [NumberField K] (A : SAV.AbVar K)
    {n : Type} [DecidableEq n] [Fintype n] (ℓ : Nat.Primes)
local notation "s" => Sp.pt (algebraMap K ℂ)
local notation "E" => scheme A
local notation "V" => MumfordTateAbelian.RationalTate E ℓ

theorem points_agree (g : GK K) (x : geometricPoints A) :
    action A g x = (MumfordTateAbelian.galoisOnPoints E g).toAdditive x :=
  rfl

theorem tate_agrees (g : GK K) (x : PTate (ℓ : ℕ) (A.Point (AlgebraicClosure K))) :
    into_tate (ℓ : ℕ) (MRGeometry.transport A) (PTate.map (A.act (absolute K g)) x) =
      MumfordTateAbelian.tateAction E ℓ g (into_tate (ℓ : ℕ) (MRGeometry.transport A) x) :=
  into_action (ℓ : ℕ) (MRGeometry.transport A) (MumfordTateAbelian.galoisOnPoints E g).toAdditive
    (A.act (absolute K g)) (fun x => (intertwines A g x).trans (points_agree A g _)) x

variable [ArtinKit]
    (r : (Cell.single (group A).alg).Frames (algebraMap K ℂ) 1 n) (pp : PP)

theorem related (hx : (r.sys pp K).Etale)
    (e : (n → ℤ) ≃ₗ[ℤ] MRScout.Digits.L A) : Related ℓ e (r.sys pp K).dual := by
  obtain ⟨b,hb⟩ := Fiber.exists_basis E ℓ r pp
  exact dual_related ℓ e b (into_tate (ℓ : ℕ) (MRGeometry.transport A))
    (into_scale (ℓ : ℕ) (MRGeometry.transport A)) (into_span (ℓ : ℕ) (MRGeometry.transport A))
    hx (MumfordTateAbelian.tateAction E ℓ) hb (tate_agrees A ℓ)

end MRGeometry.Native
#print axioms MRGeometry.Native.points_agree
#print axioms MRGeometry.Native.tate_agrees
#print axioms MRGeometry.Native.related
