import MRField.Release.QAProbeWorkingTransport
import MRField.Release.QAProbeNativeOutside

/-! Support of the actual column selected in a working lattice,
including vertices away from the monochromatic face. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000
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

open MRChecks.Power MRChecks.Raw
open MRField.Orbit MRScout.Tower
attribute [local instance 5000] pieceAdd pieceModule

open MRScout MRScout.Tower MRScout.Reduction MRScout.Scalar QACorner
open Inflation
namespace Transport
variable {R : Type} [AddCommGroup R] {L : QAProbe.Native.Working A p t R}
    (B : Transport L) (F : r.Panel e.event) (j : Fin l) (ht : t ≤ m) (side : Bool)

theorem working_zero {P : QADuality.Piece A p t} (T : QAInterp.Working P)
    (m : ℕ) (side : Bool) (χ : Character k) (g : SAV.GK k)
    (quiet : QAInterp.Quiet A p g) (he : χ g = 1) :
    T.value m side χ g = 0 := by
  by_cases act : P.Active m side χ
  · have v := T.valid side χ act
    apply Subtype.ext
    exact v.choose_spec.1.quiet g quiet (signed_one side v.choose g he)
  rw [QAInterp.Working.value,dite_eq_right act]
  rfl

private theorem collapse {V U R : Type} [CommRing R] [AddCommGroup V] [AddCommGroup U]
    [Module R V] [Module R U] (f : U →ₗ[R] V) (x y : U) (π r : R)
    (ρ : Module.End R V) (hx : x = 0) (hy : ρ (f y) = f y) (hr : r = 1) :
    π • f x - r • ρ (f y) + f y = 0 := by
  rw [hx,map_zero,hy,hr,smul_zero,one_smul,zero_sub,neg_add_cancel]

theorem vanish (z : F.Vertex) (g : SAV.GK k)
    (quiet : QAInterp.Quiet A p g) (he : F.χ z g = 1) :
    (B.column F j ht side).val z g = 0 := by
  have val := working_zero B.start m side (F.χ z) g quiet he
  have rep : L.P.representation g (B.embed B.shift) = B.embed B.shift :=
    Subtype.ext (quiet_rep A _ quiet _)
  exact collapse B.embed _ B.shift (Coeff.pi p t)
    (scalar p t (signed side (F.χ z) (layer_order F j ht z) g)⁻¹)
    (L.P.representation g) val rep (by rw [signed_one side _ g he,inv_one,map_one])

theorem outside (hs : badPlaces A p ⊆ s.S) (u v : F.Vertex) (I : Finset (Fin l))
    {q : Nat.Primes} (ι : qbar →+* Qpbar q.val)
    (hout : ¬ Panel.faceSupport F u v I (finPlace (Arch.number k) ι))
    {g : G₀} (hg : g ∈ inertiaAt (Arch.number k) ι) :
    (B.column F j ht side).coeff u v g I = 0 := by
  have hw : finPlace (Arch.number k) ι ∉ fixed F := fun e => hout (.inl e)
  have hq := good_outside A p hs (w := finPlace (Arch.number k) ι)
    (fun e => hw (.inl e)) q ι rfl g hg
  rw [Column.coeff,← (B.column F j ht side).decode_zero #I]
  apply congrArg
  rw [Column.raw,MRChecks.Raw.diff,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro S hS
  rw [Pi.smul_apply,empty_union,B.vanish F j ht side _ _ hq,smul_zero]
  apply character_at_inertia _ ι _ hg
  apply outside_ram F _ _ hw
  intro i he
  by_cases hi : i ∈ S
  · rw [face,ite_eq_left hi] at he
    exact hout (.inr (.inr ⟨i,(mem_powerset.mp hS) hi,he⟩))
  rw [face,ite_eq_right hi] at he
  exact hout (.inr (.inl ⟨i,he⟩))
end Transport
end QAProbe.Native
#print axioms QAProbe.Native.Transport.working_zero
#print axioms QAProbe.Native.Transport.vanish
#print axioms QAProbe.Native.Transport.outside
