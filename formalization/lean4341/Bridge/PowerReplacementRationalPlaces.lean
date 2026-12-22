import Bridge.PowerReplacementRationalField
import Bridge.CurveInertia
import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc

/-!
# Completely split local factors in a possibly nonnormal field

A place of local degree one has a single embedding into an algebraic closure
of the local field. OAI's local action characterizes these embeddings by
invariance under every element of the local Galois group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
namespace ECPoints.Exclusion.PrimeIdeals
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits hiding FinPlace
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open scoped Classical Topology
open OAI.NumberTheory.Transcendence.Arith
open IntermediateField
variable (J : IntermediateField ℚ QB) [NumberField J] (q : Nat.Primes)

def degreeOne : Finset (FinPlace J) := (pPlaces J q.val).filter fun v => v.deg = 1

theorem mem_degreeOne (v : FinPlace J) :
    v ∈ degreeOne J q ↔ v.resPrime = q ∧ v.deg = 1 := by
  rw [degreeOne,Finset.mem_filter,mem_pPlaces]
  exact and_congr Subtype.ext_iff.symm Iff.rfl

theorem unram_e (hu : Unram J q) (v : FinPlace J) (hv : v.resPrime = q) : v.e = 1 :=
  ((ECPoints.Discriminant.unram_iff J q).mp hu).ramificationIdx_eq_one
    ⟨by rw [v.under_int,hv]⟩

theorem deg_one (φ : J →+* QL q) : (PPlace.ofHom q.val φ).val.deg = 1 ↔
    ∀ g : GLoc q, ∀ x : J, g (φ x) = φ x := by
  have e := Local.degree_one_iff (p := q.val) (show J →+* PadicAlgCl q from φ)
  simp only [IntermediateField.mem_bot,InfiniteGalois.mem_range_algebraMap_iff_fixed] at e
  exact e.trans forall_comm

theorem degreeOne_count :
    Nat.card {φ : J →+* QL q // (PPlace.ofHom q.val φ).val.deg = 1} =
      (degreeOne J q).card := by
  let A := {φ : J →+* QL q // (PPlace.ofHom q.val φ).val.deg = 1}
  let f : A → ↥(degreeOne J q) := fun φ =>
    ⟨(PPlace.ofHom q.val φ.val).val, (mem_degreeOne J q _).mpr
      ⟨Subtype.ext (PPlace.ofHom q.val φ.val).property,φ.property⟩⟩
  rw [← Fintype.card_coe (degreeOne J q),← Nat.card_eq_fintype_card]
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro a b h
    let v : PPlace J q.val := PPlace.ofHom q.val a.val
    have hv : (PPlace.ofHom q.val b.val) = v :=
      Subtype.ext (congrArg (fun z : ↥(degreeOne J q) => z.val) h.symm)
    have he : Nat.card {σ : J →+* QL q // PPlace.ofHom q.val σ = v} = 1 :=
      (v.card_fiber (QL q)).trans a.property
    obtain ⟨hs,_⟩ := Nat.card_eq_one_iff_unique.mp he
    exact Subtype.ext (congrArg (fun z : {σ : J →+* QL q // PPlace.ofHom q.val σ = v} => z.val) (hs.elim ⟨a.val,rfl⟩ ⟨b.val,hv⟩))
  · rintro ⟨w,hw⟩
    obtain ⟨hq,hd⟩ := (mem_degreeOne J q w).mp hw
    let v : PPlace J q.val := ⟨w,congrArg Subtype.val hq⟩
    have he : Nat.card {σ : J →+* QL q // PPlace.ofHom q.val σ = v} = 1 :=
      (v.card_fiber (QL q)).trans hd
    obtain ⟨_,⟨σ,hσ⟩⟩ := Nat.card_eq_one_iff_unique.mp he
    refine ⟨⟨σ,?_⟩,Subtype.ext (congrArg (fun z : PPlace J q.val => z.val) hσ)⟩
    rw [hσ]
    exact hd

end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.unram_e
#print axioms ECPoints.Exclusion.PrimeIdeals.deg_one
#print axioms ECPoints.Exclusion.PrimeIdeals.degreeOne_count
