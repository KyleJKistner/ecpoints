import MRField.Release.QAProbeScaled
import MRField.Release.QAProbeDifference

/-! Switching o on a larger old rectangle preserves the two residual
functions on every old slot, with their actual cleared scaling. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6400
namespace QAProbe
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions MRChecks.Cochains MRChecks.Primitive
open Panel MRField.Orbit
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

local notation "G₀" => GK (Arch.number k)

namespace Side.Scale
variable {V : Type} [AddCommGroup V] {j : Fin l} {B : Finset (Fin l)}
    {X : Side (GK (Arch.number k)) (Coeff.pi p t) p j B V} {L : X.Scale A}
    {ht : t ≤ m} {sign : Bool} {shift : Trace A p t} {u v : F.Vertex}
    {R : Digit p t (MRField.Geom A) V}
    (H : L.Along F ht sign shift u v R)

structure Extended (L : X.Scale A) (F : r.Panel e.event)
    (ht : t ≤ m) (sign : Bool) (shift : Trace A p t) (u w : F.Vertex) (o : Fin l) : Prop where
  trace : Panel.Integral F j ht sign shift u w (insert o B)
  cleared : ∀ g I, I ⊆ B →
    L.f (oldCoeff F j ht sign shift u w g (insert o I)) ∈
      MRChecks.Power.multiples (Coeff.pi p t) L.d X.box.U

include H in
theorem Along.unchanged {w : F.Vertex} {o : Fin l} (out : o ∉ B)
    (agree : ∀ i ∈ B, w i = v i)
    (ext : L.Extended F ht sign shift u w o) (g : G₀)
    (I : Finset (Fin l)) (hi : I ⊆ B) :
    R.read (oldCoeff F j ht sign shift (face F u w {o}) w g I) =
      R.read (oldCoeff F j ht sign shift u v g I) := by
  obtain ⟨z,hz⟩ := ext.cleared g I hi
  have scale : L.f (oldCoeff F j ht sign shift (face F u w {o}) w g I) =
      Coeff.pi p t ^ L.d • (X.box.raw g I + Coeff.pi p t • z) := by
    rw [ext.trace.reanchor g (insert_subset_insert o hi) (notMem_mono hi out),
      map_add,map_smul,hz,old_agree F j ht sign shift u w v g I (fun a ha => agree a (hi ha)),
      H.projected g I hi,smul_add,smul_comm (Coeff.pi p t)]
  rw [H.digit,L.digit_eq scale,L.digit_eq (H.projected g I hi),map_add,map_smul,
    X.box.killed,add_zero]

end Side.Scale

namespace ReadingPlan.Scaled
variable {P : ReadingPlan A m t W} {v : Fin 3 → F.Vertex} {b : Boxes W}
    (S : P.Scaled F v b)

structure Extra (w : F.Vertex) : Prop where
  other : F.prime (w P.o) ≠ F.prime (v 0 P.o)
  agree : ∀ i ∈ W.J, w i = alternative F W v b i
  left : S.L.Extended F P.ht P.red.sign (P.red.shift P.red.sign) (v 0) w P.o
  right : S.R.Extended F P.ht (!P.red.sign) (P.red.shift (!P.red.sign)) (v 0) w P.o

variable {S} {w : F.Vertex}

theorem Extra.pair (H : S.Extra w) (g : G₀) (I : Finset (Fin l)) (hi : I ⊆ W.J) :
    P.pair F (face F (v 0) w {P.o}) w g I =
      P.pair F (v 0) (alternative F W v b) g I :=
  Prod.ext (S.left.unchanged P.o_out H.agree H.left g I hi)
    (S.right.unchanged P.o_out H.agree H.right g I hi)

theorem Extra.away (H : S.Extra w) (I : Finset (Fin l)) (hi : I ⊆ W.J) :
    ¬ faceSupport F (face F (v 0) w {P.o}) w I (F.prime (v 0 P.o)) := by
  rintro (h|⟨a,ha⟩|⟨a,ha,he⟩)
  · exact prime_out F _ h
  · by_cases h : a = P.o
    · subst a
      exact H.other (by simpa [face] using ha)
    exact F.distinct _ _ h ha
  exact F.distinct (w a) (v 0 P.o) (fun e => P.o_out (e ▸ hi ha)) he

theorem Extra.quiet (H : S.Extra w) (hs : badPlaces A p ⊆ s.S)
    {q : Nat.Primes} (ρ : qbar →+* Qpbar q)
    (at_o : finPlace (Arch.number k) ρ = F.prime (v 0 P.o))
    {g : GK (Arch.number k)} (hg : g ∈ inertiaAt (Arch.number k) ρ)
    (I : Finset (Fin l)) (hi : I ⊆ W.J) :
    P.pair F (v 0) (alternative F W v b) g I = 0 := by
  rw [← H.pair g I hi]
  exact P.red.pair_quiet F P.z P.ht hs _ _ _ ρ (at_o.symm ▸ H.away I hi) hg

end ReadingPlan.Scaled
end QAProbe
#print axioms QAProbe.Side.Scale.Along.unchanged
#print axioms QAProbe.ReadingPlan.Scaled.Extra.pair
#print axioms QAProbe.ReadingPlan.Scaled.Extra.away
#print axioms QAProbe.ReadingPlan.Scaled.Extra.quiet
