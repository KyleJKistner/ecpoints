
import OAI.NumberTheory.ShaAV.Projectivize.Projectivize
import OAI.NumberTheory.ShaAV.Line.Cube
import OAI.NumberTheory.ShaAV.Line.StandardProof
import OAI.NumberTheory.ShaAV.Line.ReembedProof
import OAI.NumberTheory.ShaAV.Metric.Proof
import OAI.NumberTheory.ShaAV.Smooth.Discharge
import OAI.NumberTheory.ShaAV.NN.Proof
import OAI.NumberTheory.ShaAV.Disc.Proof
import OAI.NumberTheory.ShaAV.Torus.Instance
import OAI.NumberTheory.ShaAV.Descent.MW
import OAI.NumberTheory.ShaAV.Descent.Model
import OAI.NumberTheory.ShaAV.Pow.Points

/-!
# Projective models and the Mordell-Weil theorem

The required instances are supplied by the geometry and height part
of ShaAV. This path does not use finiteness of the Tate-Shafarevich group.
-/
noncomputable section
set_option autoImplicit false
namespace MRField.Models
open SAV
attribute [local instance] PV.cubeLaw

theorem standard : ReembedKit := reembedKit AV.standard

theorem finite_generation {k : Type} [Field k] [NumberField k] (A : AbVar k)
    (K : Type) [Field K] [NumberField K] [Algebra k K] :
    Module.Finite ℤ (A.Point K) := by
  let _ := standard
  exact MW.fg A K

end MRField.Models
#print axioms MRField.Models.finite_generation
