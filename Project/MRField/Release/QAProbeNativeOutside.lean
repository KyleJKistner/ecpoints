import MRField.Release.QAProbeNativeIdle

/-! Uniform support on arbitrary updated cochains, including inactive
characters. At the extra anchor the proper-face displacement transfers
vanishing from a face on which that prime is completely absent. -/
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

open MRChecks.Power MRChecks.Raw
open MRField.Orbit MRScout.Tower
attribute [local instance 5000] pieceAdd pieceModule


open MRScout MRScout.Tower MRScout.Reduction MRScout.Scalar QACorner
open Inflation
namespace Working
variable {R : Type} [AddCommGroup R]
    (L : Working A p t R) (F : r.Panel e.event) (j : Fin l) (ht : t ≤ m) (side : Bool)

theorem vanish (z : F.Vertex) (g : SAV.GK k)
    (quiet : QAInterp.Quiet A p g) (he : F.χ z g = 1) :
    (L.column F j ht side).val z g = 0 := by
  have val : L.P.value m side (F.χ z) g = 0 := by
    by_cases act : L.P.Active m side (F.χ z)
    · obtain ⟨h,hx,_⟩ := L.P.valid _ _ act
      exact hx.quiet g quiet (signed_one side h g he)
    rw [QADuality.Piece.value,dite_eq_right act]
    rfl
  have rep : L.P.representation g L.shift = L.shift :=
    Subtype.ext (quiet_rep A _ quiet _)
  change Coeff.pi p t • L.P.value m side (F.χ z) g -
    scalar p t (signed side (F.χ z) (layer_order F j ht z) g)⁻¹ • L.P.representation g L.shift +
    L.shift = 0
  rw [val,rep,signed_one side _ g he,inv_one,map_one,smul_zero,one_smul,zero_sub,neg_add_cancel]

theorem outside (hs : badPlaces A p ⊆ s.S) (u v : F.Vertex) (I : Finset (Fin l))
    {q : Nat.Primes} (ι : qbar →+* Qpbar q.val)
    (hout : ¬ Panel.faceSupport F u v I (finPlace (Arch.number k) ι))
    {g : G₀} (hg : g ∈ inertiaAt (Arch.number k) ι) :
    (L.column F j ht side).coeff u v g I = 0 := by
  have hw : finPlace (Arch.number k) ι ∉ fixed F := fun e => hout (.inl e)
  have hq := good_outside A p hs (w := finPlace (Arch.number k) ι)
    (fun e => hw (.inl e)) q ι rfl g hg
  rw [Column.coeff,← (L.column F j ht side).decode_zero #I]
  apply congrArg
  rw [Column.raw,MRChecks.Raw.diff,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro S hS
  rw [Pi.smul_apply,empty_union,L.vanish F j ht side _ _ hq,smul_zero]
  apply character_at_inertia _ ι _ hg
  apply outside_ram F _ _ hw
  intro i he
  by_cases hi : i ∈ S
  · rw [face,ite_eq_left hi] at he
    exact hout (.inr (.inr ⟨i,(mem_powerset.mp hS) hi,he⟩))
  rw [face,ite_eq_right hi] at he
  exact hout (.inr (.inl ⟨i,he⟩))
end Working

namespace Shape
variable (S : Shape A m t W) (F : r.Panel e.event) (E : ByOption F)
    (u v : F.Vertex) (hs : badPlaces A p ⊆ s.S)
local notation "D" => S.design F E
include hs

theorem outside (I : Finset (Fin l)) {q : Nat.Primes} (ι : qbar →+* Qpbar q.val)
    (hout : ¬ Panel.faceSupport F u v I (finPlace (Arch.number k) ι))
    {g : G₀} (hg : g ∈ inertiaAt (Arch.number k) ι) :
    (D).val u v g I = 0 :=
  Prod.ext (S.left.outside F _ _ _ hs u v I ι hout hg)
    (S.right.outside F _ _ _ hs u v I ι hout hg)

theorem outside_extra (w : F.Vertex) (fit : S.Extra F u w)
    (same : ∀ i ∈ W.J, w i = v i) (other : F.prime (w S.o) ≠ F.prime (u S.o))
    (I : Finset (Fin l)) (hi : I ⊆ W.J)
    {q : Nat.Primes} (ι : qbar →+* Qpbar q.val)
    (eq : finPlace (Arch.number k) ι = F.prime (u S.o))
    {g : G₀} (hg : g ∈ inertiaAt (Arch.number k) ι) : (D).val u v g I = 0 := by
  have no : S.o ∉ I := fun hm => S.o_out (hi hm)
  have hx : (D).val (face F u w {S.o}) w g I = (D).val u w g I :=
    Prod.ext ((S.X F).extra u w I no (fit I hi).1 g)
      ((S.Y F).extra u w I no (fit I hi).2 g)
  rw [← (D).agree u w v g I (fun i he => same i (hi he)),← hx]
  apply S.outside F E _ _ hs _ ι _ hg
  rw [eq]
  rintro (h|⟨i,h⟩|⟨i,hm,h⟩)
  · exact prime_out F _ h
  · have e := direction F (face F u w {S.o} i) (u S.o) (congrArg FinPlace.resPrime h)
    rw [e] at h
    exact other (by simpa [face] using h)
  exact no ((direction F (w i) (u S.o) (congrArg FinPlace.resPrime h)) ▸ hm)

end Shape
end QAProbe.Native
#print axioms QAProbe.Native.Working.vanish
#print axioms QAProbe.Native.Working.outside
#print axioms QAProbe.Native.Shape.outside
#print axioms QAProbe.Native.Shape.outside_extra
