import MRField.Release.QAProbeDesign
import MRField.Release.QACornerAnchorSet

/-! The support of the primitive stored by the design coincides with
the §6 anchor support. With the extra direction switched it is the
support of the §6 comparison with just that extra place deleted. -/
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

namespace Design
open QACorner.Rows
variable (D : Design F W) {M : ℕ} (Y : F.Matrix M) (u v : Fin l → Fin M)
local notation "S" => D.sites (F.corner Y u) (F.corner Y v)

theorem sites_eq : S = oldSupport F Y u v D.z W.J D.o := by
  ext w
  constructor
  · rintro (hw | ⟨j,hz,ho,eq⟩ | ⟨j,hj,eq⟩)
    · exact .inl hw
    · exact .inr ⟨j,hz,ho,.inl eq⟩
    exact .inr ⟨j,fun e => D.z_out (e ▸ hj),fun e => D.o_out (e ▸ hj),.inr ⟨hj,eq⟩⟩
  rintro (hw | ⟨j,hz,ho,eq|⟨hj,eq⟩⟩)
  · exact .inl hw
  · exact .inr (.inl ⟨j,hz,ho,eq⟩)
  exact .inr (.inr ⟨j,hj,eq⟩)

theorem sites_sub : S ⊆ retain F Y u v D.z W.J := by
  rintro w (hw | ⟨j,hz,ho,eq⟩ | ⟨j,hj,eq⟩)
  · exact .inl hw
  · refine .inr ⟨j,hz,.inl ?_⟩
    simpa [row,Experiment.Axes.Panel.corner,QAInterp.vertex] using eq
  refine .inr ⟨j,fun e => D.z_out (e ▸ hj),.inr ?_⟩
  simpa [row,Experiment.Axes.Panel.corner,QAInterp.vertex,hj] using eq

theorem sites_extended :
    retain F Y (QAInterp.vertex u v {D.o}) v D.z W.J = insert (F.prime (Y D.o (v D.o))) S := by
  rw [D.sites_eq Y u v]
  exact extended F Y u v D.z W.J D.o (by simp [D.diff.symm,D.o_out])

theorem sites_extra (a : F.OptionAt D.o) : F.prime a ∉ S := by
  rw [D.sites_eq Y u v]
  exact excludes F Y u v D.z W.J D.o (.inr rfl) a

end Design
end QAProbe.Native
#print axioms QAProbe.Native.Design.sites_eq
#print axioms QAProbe.Native.Design.sites_sub
#print axioms QAProbe.Native.Design.sites_extended
#print axioms QAProbe.Native.Design.sites_extra
