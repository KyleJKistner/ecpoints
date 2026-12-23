import MRField.Release.ScoutMarkedRank

/-!
# Charge the abandoned fixed places once

Keep one mark at each place of an arbitrary original list. The
enlarged exceptional set may meet this list. The resulting cost
depends only on the enlarged set and the dimension of H.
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

open Finset
variable {B : IntermediateField ℚ ℂ} [NumberField B]

theorem filter_places (A : Set (FinPlace B)) (ha : A.Finite)
    (J : Finset Point) (uniq : Set.InjOn (site B) J) :
    ∃ (P : Set (FinPlace B)) (_ : Fintype P) (m : P → Point),
      P ⊆ site B '' (J : Set Point) ∧ (∀ v ∈ P, v ∉ A) ∧ (∀ v, site B (m v) = v.val) ∧
      ∀ (f : Point → ℕ) (d : ℕ), (∀ v, f v ≤ d) →
        ∑ v ∈ J, f v ≤ ∑ v : P, f (m v) + Nat.card A * d := by
  let keep := fun v => site B v ∉ A
  let R := J.filter keep
  let E := J.filter fun v => ¬keep v
  let P := site B '' (R : Set Point)
  have r : (R : Set Point) ⊆ J := filter_subset _ _
  let a : (R : Set Point) ≃ P := Equiv.Set.imageOfInjOn _ _ (uniq.mono r)
  let _ := Fintype.ofEquiv _ a
  let m : P → Point := fun v => (a.symm v).val
  refine ⟨P,inferInstance,m,Set.image_mono r,?_,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact (mem_filter.mp hv).2
  · exact fun v => congrArg Subtype.val (a.apply_symm_apply v)
  intro f d bound
  have sum : ∑ v : P, f (m v) = ∑ v ∈ R, f v :=
    (Equiv.sum_comp a.symm (fun u : (R : Set Point) => f u.val)).trans
      (Finset.sum_finset_coe f R)
  let j : E → A := fun v => ⟨site B v.val,not_not.mp (mem_filter.mp v.property).2⟩
  have inj : Injective j := fun x y h => Subtype.ext
    (uniq (mem_filter.mp x.property).1 (mem_filter.mp y.property).1 (congrArg Subtype.val h))
  have := ha.to_subtype
  have card : E.card ≤ Nat.card A := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective j inj
  rw [sum,← sum_filter_add_sum_filter_not J keep f]
  apply Nat.add_le_add_left
  calc
    ∑ v ∈ E, f v ≤ ∑ _v ∈ E, d := sum_le_sum fun v _ => bound v
    _ = E.card * d := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right d card

end MRScout.Residual
#print axioms MRScout.Residual.filter_places
