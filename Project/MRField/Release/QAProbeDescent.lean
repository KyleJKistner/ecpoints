import MRField.Release.QAProbeUnused
import MRField.Release.QAProbeUnramified
import MRField.Release.QAProbeAdmissible

/-! Eliminate the two test directions from the ramification set of both
polynomial cocycles. At z use normalization and residual detection. At o
use consistency and the other option. -/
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

open Inflation
namespace ReadingPlan.Scaled
variable {P : ReadingPlan A m t W} {v : Fin 3 → F.Vertex} {b : Boxes W}
  (S : P.Scaled F v b) {d n : ℕ} {lists : Bool → Fin d → SAV.GK k}

theorem both_zero {g : GK (Arch.number k)}
    (he : ∀ I ⊆ W.J, P.pair F (v 0) (alternative F W v b) g I = 0) :
    S.T.X.cochain g = 0 ∧ S.T.Y.cochain g = 0 :=
  ⟨S.T.X.vanish (fun I hi => congrArg Prod.fst ((S.models g I hi).trans (he I hi))),
   S.T.Y.vanish (fun I hi => congrArg Prod.snd ((S.models g I hi).trans (he I hi)))⟩

variable (hs : badPlaces A p ⊆ s.S) (mono : P.Mono F v lists n) (prec : P.precision n)
  (norm : P.Norm F (v 0) P.z)
  (read : ReadsP p P.marks (F.prime (v 0 P.z)))

include hs mono prec norm in
theorem anchor_zero :
    S.T.X.cochain (Arch.group k (P.marks.τ (F.prime (v 0 P.z)))) = 0 ∧
    S.T.Y.cochain (Arch.group k (P.marks.τ (F.prime (v 0 P.z)))) = 0 := by
  apply S.both_zero
  intro I hi
  exact P.pair_zero F v lists hs mono prec b P.z _ hi (fun _ => norm)
    (fun e => (P.z_out (hi e)).elim)

include hs mono prec norm read in
theorem at_z {q : Nat.Primes} (ρ : qbar →+* Qpbar q)
    (at_z : finPlace (Arch.number k) ρ = F.prime (v 0 P.z))
    {g : GK (Arch.number k)} (hg : g ∈ inertiaAt (Arch.number k) ρ) :
    S.T.X.cochain g = 0 ∧ S.T.Y.cochain g = 0 :=
  let eq := S.anchor_zero hs mono prec norm
  ⟨S.left.vanishes_at_placement P.z_out hs read eq.1 ρ at_z hg,
    S.right.vanishes_at_placement P.z_out hs read eq.2 ρ at_z hg⟩

variable {w : F.Vertex} (extra : S.Extra w)

include hs mono prec norm read extra in
theorem unramified (g : GK (Arch.number k))
    (hg : g ∈ inertiaSet (P.sites F (v 0) (alternative F W v b))) :
    S.T.X.cochain g = 0 ∧ S.T.Y.cochain g = 0 := by
  obtain ⟨q,ρ,hout,hi⟩ := hg
  by_cases hz : finPlace (Arch.number k) ρ = F.prime (v 0 P.z)
  · exact S.at_z hs mono prec norm read ρ hz hi
  apply S.both_zero
  intro I hI
  by_cases ho : finPlace (Arch.number k) ρ = F.prime (v 0 P.o)
  · exact extra.quiet hs ρ ho hi I hI
  apply P.red.pair_quiet F P.z P.ht hs _ _ _ ρ _ hi
  rintro (h|⟨i,he⟩|⟨i,ha,he⟩)
  · exact hout (.inl h)
  · exact hout (.inr (.inl ⟨i,fun e => hz (e ▸ he.symm),fun e => ho (e ▸ he.symm),he⟩))
  exact hout (.inr (.inr ⟨i,hI ha,he⟩))

include hs mono prec norm read extra in
theorem primary :
    Inflated (P.sites F (v 0) (alternative F W v b)) S.T.X.cochain ∧
    Inflated (P.sites F (v 0) (alternative F W v b)) S.T.Y.cochain :=
  let zero := S.unramified hs mono prec norm read extra
  ⟨of_crossed S.left.cochain_lc (MRChecks.Expansion.crossed S.T.X.box) (fun g h => (zero g h).1),
    of_crossed S.right.cochain_lc (MRChecks.Expansion.crossed S.T.Y.box) (fun g h => (zero g h).2)⟩

variable [act : DistribMulAction (GK (Arch.number k)) (ZMod p)]

include hs mono prec norm read extra in
theorem scalar (f : GK (Arch.number k) → ZMod p) (lc : IsLocallyConstant f)
    (van : ∀ g ∈ inertiaSet (P.sites F (v 0) (alternative F W v b)), f g = 0)
    (eq : ∀ g h, d1 f g h = S.T.oldCup g h) : P.SolvedScaled F v b := by
  refine ⟨S,f,of_right lc ?_,eq⟩
  intro h hh g
  have e := eq g h
  rw [d1,van h hh,smul_zero,Twin.oldCup,cup,
    (S.unramified hs mono prec norm read extra h hh).2,smul_zero,map_zero] at e
  rw [zero_sub,neg_add_eq_sub] at e
  exact (sub_eq_zero.mp e).symm

end ReadingPlan.Scaled
end QAProbe
#print axioms QAProbe.ReadingPlan.Scaled.both_zero
#print axioms QAProbe.ReadingPlan.Scaled.anchor_zero
#print axioms QAProbe.ReadingPlan.Scaled.at_z
#print axioms QAProbe.ReadingPlan.Scaled.unramified
#print axioms QAProbe.ReadingPlan.Scaled.primary
#print axioms QAProbe.ReadingPlan.Scaled.scalar
