import MRField.Release.QAProbeDesignBatch

/-! Transfer an old box to a different spelling of the same
alternative on J. In particular the upper choice of the z-coordinate
can be suppressed in the archive. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200
namespace QAProbe.Native
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

open Panel
local notation "G₀" => GK (Arch.number k)

local instance QAProbeRelabelAction : DistribMulAction (GK (Arch.number k)) (ZMod p) :=
  tateAction (Arch.number k) p

namespace Design
variable {D : Design F W} {cols : Fin 3 → F.Vertex}
variable {u v w : F.Vertex} (Q : D.BoxAt u v)

def replace (same : ∀ j ∈ W.J, v j = w j) : D.BoxAt u w where
  twin := Q.twin
  model g I hi := (Q.model g I hi).trans (D.agree u v w g I (fun j h => same j (hi h)))
  lcX := Q.lcX
  lcY := Q.lcY
  lcB := by
    change IsLocallyConstant (D.reading u w)
    rw [← D.reading_agree u v w same]
    exact Q.lcB
  outside := by
    intro q ι h g hg
    rw [← D.sites_agree u v w same] at h
    obtain ⟨hx,hy,hz⟩ := Q.outside q ι h g hg
    refine ⟨hx,hy,?_⟩
    change D.reading u w g = 0
    rw [← D.reading_agree u v w same]
    exact hz
  solved := by
    intro g h
    have e := product_eq W (D.val u w) Q.twin (fun g I hi =>
      (Q.model g I hi).trans (D.agree u v w g I (fun j h => same j (hi h))))
    change MRChecks.Cochains.d1 (D.reading u w) g h = _
    rw [← D.reading_agree u v w same,e]
    exact Q.equation g h

theorem submit (d : Boxes W) (anchor : u = cols 0)
    (same : ∀ j ∈ W.J, v j = alternative F W cols d j)
    (left : ∀ a, Q.twin.X.Switches (D.mark cols a) (W.s.matchAt a d.1))
    (right : ∀ a, Q.twin.Y.Switches (D.mark cols a) (-W.s.matchAt a d.1))
    (ends : ∀ a j, endsAt W.s.l j ∨ endsAt W.s.r j →
      ∀ I ⊆ W.J, D.val u v (D.mark cols a j) I = 0) : Nonempty (D.Row cols d) := by
  subst u
  refine ⟨⟨replace Q same,left,right,?_⟩⟩
  intro a j hj I hi
  rw [← D.agree _ v _ _ I (fun j h => same j (hi h))]
  exact ends a j hj I hi

end Design
end QAProbe.Native
#print axioms QAProbe.Native.Design.replace
#print axioms QAProbe.Native.Design.submit
