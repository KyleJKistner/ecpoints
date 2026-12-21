import Selmer.MarkedPair
import Selmer.MarkedCarry
import Selmer.KummerActionSilent
import Selmer.RowsJet
import Selmer.Measured
import Selmer.ContinuousFibre
import Selmer.ProjectiveTablesRing
import Selmer.Transfer

/-!
# Local arithmetic data on a common recording square
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ActionSwitch
open Cyclotomic KummerAction Frobenius Boundary Inflation CochainLift OldPrimes
  DualNumber TrivSqZeroExt ContinuousFibre ResidualRows ProjectiveTables Primitive
open scoped Selmer.Pairing

variable {k F R Γ Λ S W V ι : Type*} [Field k] [Field F] [Group Γ] [Group Λ]
  [CommRing R] [StarRing R] [Algebra k R] [AddCommGroup W] [Module R W]
  {f : Translation.Form R W} {c : Cochain f Γ ι} {D : Roots k F}
  {L : Γ →* (F →+* F)} {A : Sites Γ S} {H : Sites Λ S}
  {old : Finset S} [DecidableEq S]


structure Record (D : Roots k F) (L : Γ →* (F →+* F)) (A : Sites Γ S)
    (c : Cochain f Γ ι) (old : Finset S) where
  family : Family D L A old
  marks : Cyclotomic.Pair D L A
  apart : marks.Apart family
  cyclo : c.χ = D.cyclo L (algebraMap k R)
  normal : ∀ v : old, (A.inertia v).Normal
  oldY : ∀ v : old, Generator A k v
  newSites : ∀ v, v = A.q₀ ∨ v = A.q₁ → Cyclotomic.Pair.NewSites (A := A) c v
  fixed : ∀ v, v ∉ old → v ≠ A.q₀ → v ≠ A.q₁ → ∀ g,
    marks.second.η.ψ (A.loc v g) = marks.first.η.ψ (A.loc v g)

namespace Record
variable (P : Record D L A c old)

abbrev K := P.family.kummer (algebraMap k R) P.cyclo

abbrev dir := P.marks.dir R

def correction (_P : Record D L A c old) (u : S → ι → W) (v : S) : ι → W :=
  if v ∈ old then c.primitive (A.σ v) else u v

omit [DecidableEq S] in
theorem fixed_zero (v) (hv : v ∉ old) (h₀ : v ≠ A.q₀) (h₁ : v ≠ A.q₁) (g) :
    P.dir.ψ (A.loc v g) = 0 := by
  simp only [dir,Cyclotomic.Pair.dir,P.fixed v hv h₀ h₁,sub_self,map_zero]

omit [DecidableEq S] in
theorem marks_ok (v) (h : v = A.q₀ ∨ v = A.q₁) :
    c.Silent (A.σ v) ∧ P.K.unramified c v :=
  P.marks.marks P.family c P.cyclo P.apart P.newSites v h

include P in
omit [DecidableEq S] in
theorem gens (v : old) : Nonempty (Generator A R v) :=
  ⟨LocalSwitch.liftGen (algebraMap k R) (P.oldY v)⟩


variable {s : Square H A} {N : Λ → Filter Λ} {O : ∀ v, H.D v → Filter (H.D v)}
  [StarRing k] [AddCommGroup V] [Module k V] {f₀ : Translation.Form k V}
  {L₀ : Λ →* Module.End k V} (red : JetReduction c s.π f₀ L₀)

structure OldResidual (_P : Record D L A c old) (red : JetReduction c s.π f₀ L₀) where
  inert : ∀ v : old, ∀ a ∈ A.inertia v, ∀ w, red.p (c.L (A.loc v a) w) = red.p w
  fr : old → V →+ V
  action : ∀ v : old, ∀ w, red.p (c.L (A.σ v) w) = fr v (red.p w)
  silent : ∀ v : old, ∀ u, fr v u = u → u = 0

include P red in
theorem old_ok [Finite R] [Finite W] (u : S → ι → W)
    (units : ∀ a, red.ρ a ≠ 0 → IsUnit a)
    (res : P.OldResidual red) :
    OldData A old c (P.correction u) := by
  have nil := JetRing.ker_nilpotent (ρ := red.ρ.toRingHom) units
  have h := P.family.old_data_of_residue _ c P.cyclo P.normal nil
    red.p red.surj red.kernel res.inert res.fr res.action res.silent
  intro v
  simpa only [correction,if_pos v.property] using h v


section Signs
variable [Fintype S] (s : Square H A)
  (T : ScalarRealization.Data H ((D.χ L).comp s.π) N O)

/-- The two local invariants use the same unramified carry convention. -/
structure Invariants (P : Record D L A c old) (s : Square H A)
    (T : ScalarRealization.Data H ((D.χ L).comp s.π) N O) where
  inv₀ : MarkedCarry.Invariant D L A A.q₀ s T
  inv₁ : MarkedCarry.Invariant D L A A.q₁ s T
  val₀ : inv₀.val (Units.mk0 _ P.marks.first.radical.hn) = 1
  val₁ : inv₁.val (Units.mk0 _ P.marks.second.radical.hn) = 1

variable [FiniteDimensional k R]

omit [StarRing k] in
theorem readings (I : P.Invariants s T) {t : R} (half : t + t = 1)
    (kill : ∀ z : LocalOne A R, s.reduced (T.dual R) (0, localD A c.χ z) = 0)
    (v : S) (hv : v = A.q₀ ∨ v = A.q₁) :
    ∃ Y : Generator A R v,
      s.reduced (T.dual R) (0,Y.supported (A.atLocal P.dir v) c.χ) = A.weight 1 v :=
  P.marks.readings c P.cyclo s T half kill
    (MarkedCarry.value P.marks.first.site _ _ s T I.inv₀ I.val₀)
    (MarkedCarry.value P.marks.second.site _ _ s T I.inv₁ I.val₁) v hv

end Signs
end Record
end Selmer.ActionSwitch

#print axioms Selmer.ActionSwitch.Record.old_ok
#print axioms Selmer.ActionSwitch.Record.readings

