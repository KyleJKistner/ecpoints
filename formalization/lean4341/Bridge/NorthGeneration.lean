import Bridge.NorthAdmissibleFields

/-!
# Good inertia in the fields obtained by switching primes

Each pair contributes at least one good prime with full inertia, even for
nonbinary switches. Two pairs generate the group away from every one prime.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate
open Additive Selmer.Primitive
open Selmer Selmer.SwitchRing.Frame.Arithmetic
open MarkedData
open scoped Fin.CommRing

namespace PrimeSwitch
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {ι : Type}
  (α : Additive North.GQ →+ Fin p.val) (B : Pairs E p (retained p α E) ι)

variable [Fintype ι] (use : Uses α B) (e : ι → Fin p.val)

variable (lc : LC₁ (𝓝) (fun g => α (ofMul g)))
local notation "L" => extension α B e
local notation "χₑ" => changed α B e

include lc in
theorem numberField : NumberField (L) := by
  let _ := (Record.cut_galois _ (specialization_lc α B e lc)).1
  exact NumberField.of_module_finite ℚ _

include lc in
theorem galois : IsGalois ℚ (L) :=
  (Record.cut_galois _ (specialization_lc α B e lc)).2

include lc in
theorem fixing (g : North.GQ) : g ∈ (L).fixingSubgroup ↔ (χₑ) (ofMul g) = 0 := by
  rw [Record.cut_fixing _ (specialization_lc α B e lc),MonoidHom.mem_ker,encode_one]

def chosen (i : ι) : Nat.Primes :=
  if e i = 1 then (B.second i).q else (B.first i).q

omit [Fintype ι] in
lemma chosen_quiet (i : ι) : Quiet E p (chosen α B e i) := by
  unfold chosen
  split
  · exact B.second_quiet i
  · exact B.first_quiet i

omit [Fintype ι] in
lemma chosen_injective : Injective (chosen α B e) := by
  intro i j h
  unfold chosen at h
  split at h <;> split at h
  · exact B.second_inj h
  · exact (B.apart _ _ h.symm).elim
  · exact (B.apart _ _ h).elim
  · exact B.first_inj h

include use in
lemma chosen_ramifies (i : ι) : ramified (chosen α B e i) (level p (χₑ)) := by
  unfold chosen
  split
  · rename_i he
    apply (second_ramifies α B use e i).mpr
    intro h
    have bad := congrArg (ZMod.finEquiv p) (he.symm.trans h)
    rw [map_one,map_zero] at bad
    exact one_ne_zero bad
  · exact (first_ramifies α B use e i).mpr (by assumption)

open ECPoints.Marked ECPoints.Ramification
variable [IsGalois ℚ (extension α B e)]
  {G : Type*} [Group G] (σ : Gal((extension α B e)/ℚ) ≃* G)
include lc use

theorem chosen_inertia (i : ι) : inertiaImage σ (chosen α B e i) = ⊤ := by
  have : FiniteDimensional ℚ (L) :=
    (Record.cut_galois _ (specialization_lc α B e lc)).1
  have prime : Fact (Nat.card G).Prime := ⟨by
    rw [Nat.card_congr σ.symm.toEquiv,IsGalois.card_aut_eq_finrank,degree α B use e lc i]
    exact p.property⟩
  obtain ⟨j,hj,h⟩ := (ramified_iff _ _ _).mp (chosen_ramifies α B use e i)
  apply (Subgroup.eq_bot_or_eq_top_of_prime_card _).resolve_left
  intro eq
  have ht : quotient σ (North.loc _ j) ∈ inertiaImage σ (chosen α B e i) := ⟨_,hj,rfl⟩
  rw [eq,Subgroup.mem_bot] at ht
  apply h
  rw [← fixing α B e lc,← kernel σ,MonoidHom.mem_ker]
  exact ht

theorem generates [Nontrivial ι] : Generates E σ := by
  obtain ⟨i,j,ne⟩ := exists_pair_ne ι
  refine twice E σ Set.univ Subgroup.closure_univ fun x _ =>
    ⟨_,_,(chosen_injective α B e).ne ne,
      (chosen_quiet α B e i).good,(chosen_quiet α B e j).good,?_,?_⟩
  · rw [chosen_inertia α B use e lc σ i]
    exact Subgroup.mem_top _
  · rw [chosen_inertia α B use e lc σ j]
    exact Subgroup.mem_top _

end PrimeSwitch
end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.chosen_inertia
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.generates
