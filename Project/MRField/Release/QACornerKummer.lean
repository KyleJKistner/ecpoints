import MRField.Release.QACornerBoundary
import MRField.TorsionDescent
import MRField.LocalCondition

/-!
# Geometric twists and the local boundary rule

This applies also after pullback to the fixed local group used by the
comparison. The lifting uses divisibility over the local closure and
torsion descent through the chosen embedding.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7500
namespace QACorner.Kummer
open MRField MRField.Orbit SAV
variable {k K B : Type} [Field k] [NumberField k] [Field K] [Field B]
  [Algebra k K] [Algebra k B] (A : AbVar k)
  {p t : ℕ} [hp : Fact p.Prime] (w : Lift k K B)
  (φ : GK K →* Indices p t) (hc : IsLocallyConstant φ)
  {H : Type} [Group H] (σ : H →* GK B)

def data :
    BoundaryData (Change.D A p t K) (Change.D A p t B)
      (Change.model A (φ.comp w.res) (Change.local_char w φ hc)) H where
  pull := σ
  embed := Change.embed A p t w
  inj := Change.injective A p t w
  commute := Change.delta_map A p t w
  stable := (ramified p t (pointAction A B) (φ.comp w.res) (Change.local_char w φ hc)).stable
  divide := (ramified p t (pointAction A B) (φ.comp w.res) (Change.local_char w φ hc)).surj
    (Orbit.divide (LastStep p t) p (PowAPI.surj A (AlgebraicClosure B) hp.out.pos))
  torsion n y hk := by
    have r := ramified p t (pointAction A B) (φ.comp w.res) (Change.local_char w φ hc)
    obtain ⟨x,_,ex⟩ := Change.torsion_descend A w (pow_pos hp.out.pos n) y (r.killed hk)
    exact ⟨x,ex⟩

theorem test (z : GK K → Change.fibre A p t K) :
    z ∘ w.res ∈ (data A w φ hc (MonoidHom.id _)).test ↔ z ∈ Change.test A φ hc w := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,funext fun g => (hy g).symm⟩
  · rintro ⟨y,hy⟩
    exact ⟨y,fun g => (congrFun hy g).symm⟩

theorem restrict {z : GK K → Change.fibre A p t K}
    (hz : z ∈ Change.test A φ hc w) :
    z ∘ (w.res.comp σ) ∈ (data A w φ hc σ).test := by
  obtain ⟨y,hy⟩ := (test A w φ hc z).mpr hz
  exact ⟨y,fun a => hy (σ a)⟩

theorem extend {z : GK K → Change.fibre A p t K}
    (onto : Function.Surjective σ)
    (hz : z ∘ (w.res.comp σ) ∈ (data A w φ hc σ).test) :
    z ∈ Change.test A φ hc w := by
  obtain ⟨y,hy⟩ := hz
  apply (test A w φ hc z).mp
  refine ⟨y,fun g => ?_⟩
  obtain ⟨a,rfl⟩ := onto g
  exact hy a

end QACorner.Kummer
#print axioms QACorner.Kummer.data
#print axioms QACorner.Kummer.test
#print axioms QACorner.Kummer.restrict
#print axioms QACorner.Kummer.extend
