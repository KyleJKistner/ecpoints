import MRField.Release.QAProbeTransportNorm
import MRField.Release.QAProbeNativeIdle

/-! A normalized mark on the starting lattice kills the old
cochain on inertia at every place above the corresponding prime. -/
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
namespace Transport.Realization
variable {R : Type} [AddCommGroup R] {L : QAProbe.Native.Working A p t R} {E : ByOption F}
    {M n : ℕ} {Y : F.Matrix M} {u v : Fin l → Fin M}
    {j : Fin l} {J' : Finset (Fin l)} {ht : t ≤ m} {side : Bool}
    {C₀ : Transport L} (B : C₀.Realization F j ht side E Y u v J' n)
local notation "u₀" => F.corner Y u
local notation "v₀" => F.corner Y v

variable {ρ : DiscreteAction (SAV.GK k) L.M} (sρ : ρ.stable L.δ)
    (top : L.AtVertex F j ht side Y u v J' ρ)

theorem inert_base {g : SAV.GK k} (hg : QAInterp.Quiet A p g) (y : L.U) :
    (B.projection sρ top).red (B.Z.base g y) = (B.projection sρ top).red y := by
  have inv : L.ρ g y = y := by
    apply L.inj
    rw [L.stable]
    exact Subtype.ext (quiet_rep A _ hg _)
  rw [B.realization.base_eq,QAInterp.base,LinearMap.smul_apply,inv,QAInterp.weight,
    ← QAInterp.digit_eq,add_smul,one_smul,mul_smul,map_add,QACorner.Projection.red_pi,add_zero]

variable (kill : ∀ x : level L.δ 1, p • x = 0)

abbrev oldSide : Side G₀ (Coeff.pi p t) p j J' R :=
  LevelSide.make (B.projection sρ top) L.ξ kill
    (LevelSide.onto (L := sρ) L.q (B.compatible top))

local notation "X" => B.oldSide sρ top kill

theorem read (g : G₀) (I : Finset (Fin l)) (hi : I ⊆ J') :
    (X).read ((X).cochain g) I = (C₀.column F j ht side).coeff u₀ v₀ g I := by
  have h := B.coeff_eq sρ top I (Shape.proper B.T.cut.out hi) ((Arch.group k).symm g)
  rw [MulEquiv.apply_symm_apply] at h
  exact (LevelSide.read _ _ _ _ _ hi).trans h.symm

theorem idle (hs : badPlaces A p ⊆ s.S) {a : Fin l} (ha : a ∉ J')
    {q : Nat.Primes} (ι : qbar →+* Qpbar q.val)
    (eq : finPlace (Arch.number k) ι = F.prime ((u₀) a))
    (g : G₀) (hg : g ∈ inertiaAt (Arch.number k) ι) (x : (X).M) : g • x = x := by
  have quiet := good_outside A p hs (F.outside ((u₀) a)) q ι eq g hg
  have he (b : Fin l) (hb : b ∈ J') : (X).box.scalar ((X).box.a g b) =
      if b = j then ((0 : ℤ) : ZMod p) else 0 := by
    change residue p t (B.Z.a ((Arch.group k).symm g) b) = _
    rw [B.slope,MulEquiv.apply_symm_apply,slope_fixed F j ht side ι u₀ v₀ eq hg b
      (fun e => ha (e ▸ hb))]
    simp
  apply sub_eq_zero.mp
  apply (X).box.unique
  intro I hI
  rw [QAProbe.Box.one_shift (X).box (X).sur g (B.inert_base sρ top quiet) j 0 he x hI]
  simp

include B sρ top kill in
theorem at_all (hs : badPlaces A p ⊆ s.S) (ok : NormalOptions F ht E)
    {a : Fin l} (ha : a ∉ J')
    (zero : ∀ I ⊆ J', (C₀.column F j ht side).coeff u₀ v₀
      (Arch.group k ((E a ((u₀) a)).τ (F.prime ((u₀) a)))) I = 0)
    {q : Nat.Primes} (ι : qbar →+* Qpbar q.val)
    (eq : finPlace (Arch.number k) ι = F.prime ((u₀) a))
    (g : G₀) (hg : g ∈ inertiaAt (Arch.number k) ι) :
    ∀ I ⊆ J', (C₀.column F j ht side).coeff u₀ v₀ g I = 0 := by
  have h0 := (X).vanish (fun I hi => (B.read sρ top kill _ I hi).trans (zero I hi))
  have he := Inertia.at_all (X).cochain (MRChecks.Expansion.crossed (X).box)
    (LevelSide.continuous _ _ _ _ B.continuous) _ _ (ok a ((u₀) a)).1
    (fun ι eq => B.idle sρ top kill hs ha ι eq) h0 ι eq hg
  intro I hi
  rw [← B.read sρ top kill _ I hi,he]
  simp [Side.read,QAProbe.Box.coord,hi]

include B sρ top in
theorem anchor_quiet (kill : ∀ x : level L.δ 1, p • x = 0)
    (hs : badPlaces A p ⊆ s.S) (ok : NormalOptions F ht E)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y i)) {q : ℕ}
    (depth : recordingDepth l q ≤ n) (bound : C₀.depth ≤ q) (scale : L.h ≤ 2*q)
    (norm : C₀.Normal F E side n q u₀ j)
    {ℓ : Nat.Primes} (ι : qbar →+* Qpbar ℓ.val)
    (eq : finPlace (Arch.number k) ι = F.prime ((u₀) j))
    (g : G₀) (hg : g ∈ inertiaAt (Arch.number k) ι) :
    ∀ I ⊆ J', (C₀.column F j ht side).coeff u₀ v₀ g I = 0 := by
  have zero := B.normalized apart depth bound scale j norm (u j)
  exact B.at_all sρ top kill hs ok B.T.cut.out zero ι eq g hg

end Transport.Realization
end QAProbe.Native
#print axioms QAProbe.Native.Transport.Realization.inert_base
#print axioms QAProbe.Native.Transport.Realization.oldSide
#print axioms QAProbe.Native.Transport.Realization.read
#print axioms QAProbe.Native.Transport.Realization.idle
#print axioms QAProbe.Native.Transport.Realization.at_all
#print axioms QAProbe.Native.Transport.Realization.anchor_quiet
