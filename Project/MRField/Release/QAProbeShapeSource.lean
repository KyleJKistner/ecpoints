import MRField.Release.QAProbeShapePair
import MRField.Release.QAProbeContinuity

/-! Source for the normalized paired projections from the arithmetic
of the chosen reserve and vanishing of old digits away from the sites. -/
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
namespace Design
variable (D : Design F W) (u v : F.Vertex)

def Silent : Prop :=
  ∀ g ∈ inertiaSet (D.sites u v), ∀ I ⊆ W.J, D.val u v g I = 0

theorem off_reserve {w : Site k} (hw : w ∉ D.sites u v) : w ∉ s.S :=
  fun he => hw (.inl (.inl he))

theorem support (odd : Odd p) : QACorner.Support (K := k) (D.sites u v) p := by
  refine ⟨?_,?_,s.u,s.fixed.clear,?_⟩
  · have le : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    obtain ⟨n,e⟩ := odd
    omega
  · intro w hw hd
    exact s.fixed.regular.tame w (D.off_reserve u v hw)
      (hd.trans (dvd_pow_self p (Nat.succ_ne_zero m)))
  intro w hw hh
  exact s.fixed.out (D.off_reserve u v hw) ((fin_mem_places w).mpr hh)
end Design

namespace Working.Realization
variable {R : Type} [AddCommGroup R] {L : Working A p t R} {E : ByOption F}
    {M n : ℕ} {Y : F.Matrix M} {u v : Fin l → Fin M}
    {j : Fin l} {J' : Finset (Fin l)} {ht : t ≤ m} {side : Bool}
    (B : L.Realization F j ht side E Y u v J' n)
local notation "u₀" => F.corner Y u
local notation "v₀" => F.corner Y v

theorem slope (g : SAV.GK k) (i : Fin l) :
    B.Z.a g i = slopeAt F j ht side u₀ v₀ (Arch.group k g) i := by
  rw [B.realization.slope_eq,grid_slope,MulEquiv.symm_apply_apply]

theorem slope_continuous (i : Fin l) :
    IsLocallyConstant (fun g => B.Z.digit (QACorner.residue p t) g i) := by
  simp only [QACorner.Facets.digit,B.slope]
  exact ((slope_lc F j ht side u₀ v₀ i).comp_continuous
    (Arch.continuous_group k)).comp (QACorner.residue p t)

variable {ρ : DiscreteAction (SAV.GK k) L.M} (sρ : ρ.stable L.δ)
    (top : L.AtVertex F j ht side Y u v J' ρ)

theorem quiet (kill : ∀ x : level L.δ 1, p • x = 0) (S : Set (Site k))
    (silent : ∀ g ∈ inertiaSet S, ∀ I ⊆ J',
      (L.column F j ht side).coeff u₀ v₀ g I = 0) : (B.projection sρ top).oldQuiet kill S := by
  let _ := AddCommGroup.zmodModule kill
  let _ := MRScout.Scalar.action (level.action 1 sρ)
  let _ := MRScout.Scalar.action (level.action (1+(#J'+1)) sρ)
  intro ℓ hl ι hv g hg
  apply QACorner.Poly.ext
  intro I hi
  rw [map_zero]
  refine ((B.projection sρ top).levels.old_coeff (QACorner.localMap (k := k) ι g) hi).trans ?_
  apply L.ξ.injective
  rw [map_zero]
  have hx := B.coeff_eq sρ top I (Shape.proper B.T.cut.out hi) (QACorner.localMap (k := k) ι g)
  have eq : Arch.group k (QACorner.localMap (k := k) ι g) = resK (Arch.number k) ι g :=
    (Arch.group k).apply_symm_apply _
  rw [eq] at hx
  exact hx.symm.trans (silent _ ⟨⟨ℓ,hl.out⟩,ι,hv,g,hg,rfl⟩ I hi)
end Working.Realization

namespace Shape.Pair
variable {S : Shape A m t W} {R : S.Form} {E : ByOption F}
    {M n : ℕ} {Y₀ : F.Matrix M} {u v : Fin l → Fin M}
    (B : S.Pair F E Y₀ u v W.J n) (T : S.Actions R F Y₀ u v)
local notation "D" => S.design F E
local notation "u₀" => F.corner Y₀ u
local notation "v₀" => F.corner Y₀ v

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

end Shape.Pair
end QAProbe.Native
#print axioms QAProbe.Native.Design.off_reserve
#print axioms QAProbe.Native.Design.support
#print axioms QAProbe.Native.Working.Realization.slope
#print axioms QAProbe.Native.Working.Realization.slope_continuous
#print axioms QAProbe.Native.Working.Realization.quiet
#print axioms QAProbe.Native.Shape.Pair.opposite
#print axioms QAProbe.Native.Shape.Pair.source
