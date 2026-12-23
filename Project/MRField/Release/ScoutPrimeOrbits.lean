import MRField.Release.ScoutTurnRecord
import MRField.Release.ScoutOrbitMap
import OAI.NumberTheory.Transcendence.Arith.Place.Unramified

/-!
# Places in the moving support

Choose an arbitrary place above each moving prime. Off the fixed
support all places above that prime form one orbit. Unramifiedness
identifies its stabilizer with the powers of arithmetic Frobenius.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh Arith.Idele
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Procyclic.Defect
open Selmer Selmer.Primitive Selmer.Bar Filter Topology Function Module
open Multiplicative NumberField
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {S U : Set (FinPlace K)} {s : Set Nat.Primes}
local notation "k" => ZMod p
local notation "π" => QuotientGroup.mk' (ramKernel U)
local notation "V" => Detection.support K s

variable {B : Type} [Field B] [NumberField B] [Algebra B K] {P : Set (FinPlace B)}
local notation "down" => FinPlace.comap (algebraMap B K)

variable (K s P) in
def support : Set (FinPlace K) := V ∪ down ⁻¹' P

omit [NumberField B] in
theorem fixed_in (P : Set (FinPlace B)) : V ⊆ support K s P := Set.subset_union_left

theorem support_finite (hs : s.Finite) (hP : P.Finite) :
    (support K s P).Finite :=
  (Detection.support_finite K hs).union
    (Set.Finite.preimage' hP (fun _ _ => FinPlace.finite_comap ..))

local notation "W" => (support K s P \ V : Set (FinPlace K))

theorem support_stable (g : Gal(K/B)) (w : FinPlace K) :
    w.comap (g : K →+* K) ∈ support K s P ↔ w ∈ support K s P := by
  change g⁻¹ • w ∈ support K s P ↔ w ∈ support K s P
  change (g⁻¹ • w).resPrime ∈ s ∨ down (g⁻¹ • w) ∈ P ↔
    w.resPrime ∈ s ∨ down w ∈ P
  rw [FinPlace.resPrime_smul,FinPlace.comap_smul]

def label (w : W) : P :=
  ⟨down w.val,w.property.1.resolve_left w.property.2⟩

variable (disj : ∀ v ∈ P, (FinPlace.resPrime v) ∉ s)

include disj in
theorem label_surjective : Surjective (label (K := K) (s := s) (P := P)) := by
  intro v
  obtain ⟨w,hw⟩ := FinPlace.comap_surjective (algebraMap B K) v.val
  have out : w ∉ V := by
    change w.resPrime ∉ s
    rw [← FinPlace.resPrime_comap (algebraMap B K) w,hw]
    exact disj _ v.property
  exact ⟨⟨w,Or.inr (show down w ∈ P from hw.symm ▸ v.property),out⟩,Subtype.ext hw⟩

theorem predecessor (g : Gal(K/B)) (w : W) :
    ∃ v : W, w.val.comap (g : K →+* K) = v.val ∧ label v = label w ∧ g • v.val = w.val := by
  have inU : g⁻¹ • w.val ∈ support K s P :=
    (support_stable (P := P) (s := s) g w.val).mpr w.property.1
  have out : g⁻¹ • w.val ∉ V := by
    change (g⁻¹ • w.val).resPrime ∉ s
    rw [FinPlace.resPrime_smul]
    exact w.property.2
  exact ⟨⟨_,inU,out⟩,rfl,Subtype.ext (FinPlace.comap_smul _ _),smul_inv_smul _ _⟩

variable [IsGalois B K] (R : ∀ v : P, FinPlace.Above (algebraMap B K) v.val)

def move (w : W) : Gal(K/B) :=
  (FinPlace.exists_smul (R (label w)).property).choose

theorem move_spec (w : W) : move R w • (R (label w)).val = w.val :=
  (FinPlace.exists_smul (R (label w)).property).choose_spec

theorem generators (nr : ∀ v, (R v).val.relE (algebraMap B K) = 1) :
    ∃ F : P → Gal(K/B), ∀ v, IsArithFrobAt (𝓞 B) (F v) (R v).val.asIdeal ∧
      ∀ g : Gal(K/B), g • (R v).val = (R v).val → g ∈ Subgroup.zpowers (F v) := by
  choose F hF using fun v => FinPlace.exists_isArithFrobAt B (R v).val
  refine ⟨F,fun v => ⟨hF v,fun g hg => ?_⟩⟩
  rw [← FinPlace.stabilizer_of_isArithFrobAt (nr v) (hF v),MulAction.mem_stabilizer_iff]
  rw [Place.smul_fin,hg]

end MRScout.Residual
#print axioms MRScout.Residual.support
#print axioms MRScout.Residual.fixed_in
#print axioms MRScout.Residual.support_finite
#print axioms MRScout.Residual.support_stable
#print axioms MRScout.Residual.label
#print axioms MRScout.Residual.label_surjective
#print axioms MRScout.Residual.predecessor
#print axioms MRScout.Residual.move
#print axioms MRScout.Residual.move_spec
#print axioms MRScout.Residual.generators
