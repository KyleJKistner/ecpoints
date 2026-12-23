import MRField.Release.Bridge.ProcyclicUnramified
import MRField.Release.Selmer.ArithDualComplex
import MRField.Release.Selmer.ArithInvLift
import MRField.Release.Selmer.ScalarRealH2

/-!
# Vanishing in the archived ordinary and scalar second cohomology groups

The comparison is on the inhomogeneous cochains themselves. In particular,
an inertia-killing restriction is the zero map on the archived scalar H².
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ECPoints.Global.Procyclic
open OAI.NumberTheory.Transcendence
open Function Selmer Selmer.Bar Selmer.Primitive
open ECPoints.Local.Unramified
open scoped Topology

local notation "Γ" => Multiplicative ZHat

section Ordinary
open Selmer.ContinuousTail Selmer.ContinuousFibre Selmer.ResidualSplitting Selmer.ArithDual

/-- The precise degree-two quotient used by the archive's ordinary complex. -/
theorem subsingleton_ordinary {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [Finite V] (L : Γ →* Module.End k V) (mul : MulCont (𝓝 : Γ → Filter Γ))
    (act : LC₁ (𝓝) L) : Subsingleton (ordinary (d L mul act 1) (d L mul act 2)) := by
  apply subsingleton_of_exact
  intro y hy
  have hc : d2 L (unpack2 y.val) = 0 := by
    funext g h i
    have e : bar L 2 y.val (g,h,i,PUnit.unit) = 0 :=
      congrFun (congrArg Subtype.val hy) (g,h,i,PUnit.unit)
    change d2 L (unpack2 y.val) g h i = 0
    rw [← e]
    simp only [d2,unpack2,bar,internal]
    abel
  have C : Cycle L (unpack2 y.val) := ⟨act,unpack2_lc y.property,hc⟩
  obtain ⟨b,hb,db,_⟩ := C.exists_primitive 0
  refine ⟨pack1 k b hb,Subtype.ext ?_⟩
  funext t
  rcases t with ⟨g,h,⟨⟩⟩
  change bar L 1 (fun a => b a.1) (g,h,PUnit.unit) = unpack2 y.val g h
  rw [← db]
  simp only [bar,internal,d1]
  abel

end Ordinary

section ScalarRing
open Selmer.ArithInv

variable {k G H : Type} [CommRing k] [Group G] [TopologicalSpace G]
  {χ : G →* k} {z : G → G → k}

/-- Reuse the archive's scalar representation, including over finite rings. -/
theorem scalar_cycle (act : LC₁ (𝓝) χ) (lc : LC₂ (𝓝) z) (closed : Boundary.d₂ χ z = 0) :
    Cycle (scalar χ) z :=
  ⟨lc_scalar act,lc,closed⟩

variable [Finite k] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [TotallyDisconnectedSpace H] {I : Subgroup H} {F : H}

/-- The off-support primitive in the precise form of Primitive.InjectiveH₂,
including its values on inertia before any normalization. -/
theorem scalar_off_support (act : LC₁ (𝓝) χ) (lc : LC₂ (𝓝) z)
    (closed : Boundary.d₂ χ z = 0) (D : Degree I F) (r : H →* G)
    (hr : Continuous r) (hi : ∀ i ∈ I, r i = 1) :
    ∃ b : H → k, LC₁ (𝓝) b ∧ d₁ (χ.comp r) b = (fun g h => z (r g) (r h)) ∧
      b F = 0 ∧ (∀ i ∈ I, b i = z 1 1) ∧ (∀ g i, i ∈ I → b (g*i) = b g) :=
  (scalar_cycle act lc closed).pull_unramified D r hr hi

end ScalarRing


section ScalarField
open Selmer.ScalarRealization

variable {k G H : Type} [Field k] [Finite k] [Group G] [TopologicalSpace G]

/-- The quotient of scalar two-cocycles by the continuous coboundaries over Ẑ. -/
theorem subsingleton_scalar {χ : Γ →* k} (T : Conditions χ (𝓝)) :
    Subsingleton T.H2 := by
  have zero (x : T.H2) : x = 0 := by
    obtain ⟨z,rfl⟩ := T.cls_surjective x
    obtain ⟨lc,closed⟩ := mem_cycles.mp z.property
    obtain ⟨b,hb,db,_⟩ := (scalar_cycle T.lc lc closed).exists_primitive 0
    exact (T.cls_zero z).mpr ⟨b,hb,db⟩
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [TotallyDisconnectedSpace H] {I : Subgroup H} {F : H}
  {χ : G →* k}

/-- A scalar local class represented by a cochain on the degree quotient vanishes. -/
theorem scalar_cls_zero {ξ : H →* k} (T : Conditions ξ (𝓝)) (D : Degree I F)
    (z : ScalarRealization.cycles ξ (𝓝)) (hz : Factors₂ D.d z.val) : T.cls z = 0 := by
  obtain ⟨lc,closed⟩ := mem_cycles.mp z.property
  obtain ⟨b,hb,db,_⟩ := (scalar_cycle T.lc lc closed).unramified D hz
  exact (T.cls_zero z).mpr ⟨b,hb,db⟩

/-- This statement uses the actual restriction map of ScalarRealH2. -/
theorem scalar_res_zero (D : Degree I F) (r : H →* G) (hr : Continuous r)
    (hi : ∀ i ∈ I, r i = 1) (T : Conditions χ (𝓝)) (U : Conditions (χ.comp r) (𝓝)) :
    ScalarRealization.res r T U (fun _ => hr.continuousAt) = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := T.cls_surjective x
  exact scalar_cls_zero U D (ScalarRealization.pull r (fun _ => hr.continuousAt) χ z)
    (factors_of_kills D r hi z.val)

end ScalarField
end ECPoints.Global.Procyclic
#print axioms ECPoints.Global.Procyclic.subsingleton_ordinary
#print axioms ECPoints.Global.Procyclic.scalar_off_support
#print axioms ECPoints.Global.Procyclic.subsingleton_scalar
#print axioms ECPoints.Global.Procyclic.scalar_res_zero
