import MRField.Release.QAProbeWorkingPairs
import MRField.Release.QAProbeTransportIdle
import MRField.Release.QAProbeTransportOutside

/-! The actual initial and final lattice readings produce the projection
source. The retained local tests are the only local input left once
the enlarged face and paired upper actions are supplied. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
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
namespace Sheets
variable {S : Shape A m t W} (U₀ : Sheets S)
    (F : r.Panel e.event) (E : ByOption F)
    (u v : F.Vertex) (hs : badPlaces A p ⊆ s.S)
local notation "D" => U₀.design F E
include hs
theorem outside (I : Finset (Fin l)) {q : Nat.Primes} (ι : qbar →+* Qpbar q.val)
    (hout : ¬ Panel.faceSupport F u v I (finPlace (Arch.number k) ι))
    {g : G₀} (hg : g ∈ inertiaAt (Arch.number k) ι) :
    (D).val u v g I = 0 :=
  Prod.ext (U₀.left.outside F _ _ _ hs u v I ι hout hg)
    (U₀.right.outside F _ _ _ hs u v I ι hout hg)

theorem outside_extra (w : F.Vertex) (fit : U₀.Extra F u w)
    (same : ∀ i ∈ W.J, w i = v i) (other : F.prime (w S.o) ≠ F.prime (u S.o))
    (I : Finset (Fin l)) (hi : I ⊆ W.J)
    {q : Nat.Primes} (ι : qbar →+* Qpbar q.val)
    (eq : finPlace (Arch.number k) ι = F.prime (u S.o))
    {g : G₀} (hg : g ∈ inertiaAt (Arch.number k) ι) : (D).val u v g I = 0 := by
  have no : S.o ∉ I := fun hm => S.o_out (hi hm)
  have hx := U₀.displaced F E u w fit g I hi
  rw [← (D).agree u w v g I (fun i he => same i (hi he)),← hx]
  apply U₀.outside F E _ _ hs _ ι _ hg
  rw [eq]
  rintro (h|⟨i,h⟩|⟨i,hm,h⟩)
  · exact prime_out F _ h
  · have e := direction F (face F u w {S.o} i) (u S.o) (congrArg FinPlace.resPrime h)
    rw [e] at h
    exact other (by simpa [face] using h)
  exact no ((direction F (w i) (u S.o) (congrArg FinPlace.resPrime h)) ▸ hm)

end Sheets

namespace Sheets.Pair
variable {S : Shape A m t W} {U₀ : Sheets S} {R : S.Form} {E : ByOption F}
    {M n q : ℕ} {Y₀ : F.Matrix M} {u v : Fin l → Fin M}
    (B : U₀.Pair F E Y₀ u v W.J n) (T : S.Actions R F Y₀ u v)

abbrev primal := B.x.projection T.sx T.first
abbrev dual := B.y.projection T.sy T.second

local notation "D" => U₀.design F E
local notation "u₀" => F.corner Y₀ u
local notation "v₀" => F.corner Y₀ v

theorem matchesPair :
    Matches R.f S.kill (B.primal T) (B.dual T) S.left.ξ S.right.ξ ((D).val u₀ v₀) := by
  refine ⟨R.pairing,?_⟩
  intro g I hi
  have hp := Shape.proper S.z_out hi
  exact Prod.ext (B.x.coeff_eq T.sx T.first I hp g).symm
    (B.y.coeff_eq T.sy T.second I hp g).symm

theorem ontoX : Function.Surjective (B.primal T).red :=
  LevelSide.onto (L := T.sx) S.left.q (B.x.compatible T.first)

theorem ontoY : Function.Surjective (B.dual T).red :=
  LevelSide.onto (L := T.sy) S.right.q (B.y.compatible T.second)

abbrev Source : Prop := (B.primal T).Source R.f S.kill (B.dual T) ((D).sites u₀ v₀)

abbrev Retained : Prop := (B.primal T).oldPlaces R.f S.kill (B.dual T) ((D).sites u₀ v₀)

def box (src : B.Source T) : (D).BoxAt u₀ v₀ :=
  (B.matchesPair T).build (B.ontoX T) (B.ontoY T) src

theorem selected (g : G₀) :
    (D).reading u₀ v₀ g =
      (B.primal T).oldPrimitive R.f S.kill (B.dual T) ((D).sites u₀ v₀) ((Arch.group k).symm g) :=
  (B.matchesPair T).selected _ g

theorem opposite (g : SAV.GK k) (i : Fin l) :
    B.y.Z.digit (QACorner.residue p t) g i = - B.x.Z.digit (QACorner.residue p t) g i := by
  rw [Facets.digit,Facets.digit,B.y.slope,B.x.slope]
  exact slopeAt_other F S.z S.ht S.sign u₀ v₀ _ (residue_pi p t) (Arch.group k g) i

theorem source (odd : Odd p) (silent : (D).Silent u₀ v₀) (retained : B.Retained T) :
    B.Source T where
  support := (D).support u₀ v₀ odd
  paired := T.paired
  opposite g i _ := B.opposite g i
  continuousX := B.x.continuous
  continuousY := B.y.continuous
  switch := B.x.slope_continuous S.z
  unramifiedX := B.x.quiet T.sx T.first S.kill _ (fun g hg I hi =>
    congrArg Prod.fst (silent g hg I hi))
  unramifiedY := B.y.quiet T.sy T.second (Residue.dual_exponent R.f S.kill) _ (fun g hg I hi =>
    congrArg Prod.snd (silent g hg I hi))
  retained := retained

variable (hs : badPlaces A p ⊆ s.S) (ok : NormalOptions F S.ht E)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y₀ i))
    (depth : recordingDepth l q ≤ n) (bound : U₀.Bounds q)
    (norm : U₀.Normal F E n q (F.corner Y₀ u) S.z)
include B T hs ok apart depth bound norm

theorem first_at_z {ℓ : Nat.Primes} (ι : qbar →+* Qpbar ℓ.val)
    (eq : finPlace (Arch.number k) ι = F.prime ((u₀) S.z))
    (g : G₀) (hg : g ∈ inertiaAt (Arch.number k) ι) :
    ∀ I ⊆ W.J, (U₀.X F).coeff u₀ v₀ g I = 0 :=
  B.x.anchor_quiet T.sx T.first S.kill hs ok apart depth bound.lb bound.lh norm.1 ι eq g hg

theorem second_at_z {ℓ : Nat.Primes} (ι : qbar →+* Qpbar ℓ.val)
    (eq : finPlace (Arch.number k) ι = F.prime ((u₀) S.z))
    (g : G₀) (hg : g ∈ inertiaAt (Arch.number k) ι) :
    ∀ I ⊆ W.J, (U₀.Y F).coeff u₀ v₀ g I = 0 :=
  B.y.anchor_quiet T.sy T.second (Residue.dual_exponent R.f S.kill) hs ok apart
    depth bound.rb bound.rh norm.2 ι eq g hg

theorem quiet_at_z {ℓ : Nat.Primes} (ι : qbar →+* Qpbar ℓ.val)
    (eq : finPlace (Arch.number k) ι = F.prime ((u₀) S.z))
    (g : G₀) (hg : g ∈ inertiaAt (Arch.number k) ι) :
    ∀ I ⊆ W.J, (D).val u₀ v₀ g I = 0 :=
  fun I hi => Prod.ext (B.first_at_z T hs ok apart depth bound norm ι eq g hg I hi)
    (B.second_at_z T hs ok apart depth bound norm ι eq g hg I hi)

theorem silent (extra : U₀.Enlargement F u₀ v₀) : (D).Silent u₀ v₀ := by
  rintro g ⟨ℓ,ι,hout,hg⟩ I hi
  by_cases hz : finPlace (Arch.number k) ι = F.prime ((u₀) S.z)
  · exact B.quiet_at_z T hs ok apart depth bound norm ι hz g hg I hi
  by_cases ho : finPlace (Arch.number k) ι = F.prime ((u₀) S.o)
  · exact U₀.outside_extra F E u₀ v₀ hs extra.w extra.fit extra.same extra.other I hi ι ho hg
  apply U₀.outside F E u₀ v₀ hs I ι _ hg
  rintro (he|⟨j,he⟩|⟨j,hj,he⟩)
  · exact hout (.inl he)
  · have hjz : j ≠ S.z := by rintro rfl; exact hz he.symm
    have hjo : j ≠ S.o := by rintro rfl; exact ho he.symm
    exact hout (.inr (.inl ⟨j,hjz,hjo,he⟩))
  exact hout (.inr (.inr ⟨j,hi hj,he⟩))

theorem source_of_shift (extra : U₀.Enlargement F u₀ v₀)
    (odd : Odd p) (retained : B.Retained T) : B.Source T :=
  B.source T odd (B.silent T hs ok apart depth bound norm extra) retained

end Sheets.Pair
end QAProbe.Native
#print axioms QAProbe.Native.Sheets.outside
#print axioms QAProbe.Native.Sheets.outside_extra
#print axioms QAProbe.Native.Sheets.Pair.matchesPair
#print axioms QAProbe.Native.Sheets.Pair.ontoX
#print axioms QAProbe.Native.Sheets.Pair.ontoY
#print axioms QAProbe.Native.Sheets.Pair.box
#print axioms QAProbe.Native.Sheets.Pair.selected
#print axioms QAProbe.Native.Sheets.Pair.opposite
#print axioms QAProbe.Native.Sheets.Pair.source
#print axioms QAProbe.Native.Sheets.Pair.quiet_at_z
#print axioms QAProbe.Native.Sheets.Pair.silent
#print axioms QAProbe.Native.Sheets.Pair.source_of_shift
