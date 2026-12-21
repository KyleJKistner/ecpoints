import Bridge.NorthAdmissible

/-!
# Field consequences under the exact baseline inertia conditions

The baseline uses the first marked local character on inertia,
and is unramified at the second prime of each pair. Its values
on Frobenius at these primes are unrestricted. No vanishing is
assumed at previously ramified silent primes.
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

structure Uses : Prop where
  first : ∀ i, ∀ j ∈ North.inertia (B.first i).q,
    α (ofMul (North.loc (B.first i).q j)) = (B.first i).character
      (ofMul (North.loc (B.first i).q j))
  second : ∀ i, ∀ j ∈ North.inertia (B.second i).q,
    α (ofMul (North.loc (B.second i).q j)) = 0

variable [Fintype ι] (use : Uses α B) (e : ι → Fin p.val)
local notation "F" => Fin p.val

include use in
lemma first_inertia (i : ι) {j : North.GLoc (B.first i).q}
    (hj : j ∈ North.inertia (B.first i).q) :
    changed α B e (ofMul (North.loc (B.first i).q j)) =
      (1-e i) * (B.first i).character (ofMul (North.loc (B.first i).q j)) := by
  rw [changed_apply,use.first i j hj,Finset.sum_eq_single i]
  · rw [(B.second i).char_other (B.apart i i) _ hj,zero_sub,mul_neg,sub_mul,one_mul,
      sub_eq_add_neg]
  · intro l _ hli
    have hn : (B.first i).q ≠ (B.first l).q := fun h => hli (B.first_inj h.symm)
    rw [(B.first l).char_other hn _ hj,(B.second l).char_other (B.apart i l) _ hj,
      sub_self,mul_zero]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

include use in
lemma second_inertia (i : ι) {j : North.GLoc (B.second i).q}
    (hj : j ∈ North.inertia (B.second i).q) :
    changed α B e (ofMul (North.loc (B.second i).q j)) =
      e i * (B.second i).character (ofMul (North.loc (B.second i).q j)) := by
  rw [changed_apply,use.second i j hj,zero_add,Finset.sum_eq_single i]
  · rw [(B.first i).char_other (B.apart i i).symm _ hj,sub_zero]
  · intro l _ hli
    have hn : (B.second i).q ≠ (B.second l).q := fun h => hli (B.second_inj h.symm)
    rw [(B.second l).char_other hn _ hj,(B.first l).char_other (B.apart l i).symm _ hj,
      sub_self,mul_zero]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

lemma other_inertia {q : Nat.Primes} (hq : q ∉ B.selected) {j : North.GLoc q}
    (hj : j ∈ North.inertia q) :
    changed α B e (ofMul (North.loc q j)) = α (ofMul (North.loc q j)) := by
  rw [changed_apply,Finset.sum_eq_zero,add_zero]
  intro i _
  have ha : q ≠ (B.first i).q := fun h => hq (Or.inl ⟨i,h.symm⟩)
  have hb : q ≠ (B.second i).q := fun h => hq (Or.inr ⟨i,h.symm⟩)
  rw [(B.first i).char_other ha j hj,(B.second i).char_other hb j hj,sub_self,mul_zero]

include use in
theorem first_ramifies (i : ι) :
    ramified (B.first i).q (level p (changed α B e)) ↔ e i ≠ 1 := by
  rw [ramified_iff]
  constructor
  · rintro ⟨j,hj,h⟩ he
    apply h
    rw [first_inertia α B use e i hj,he,sub_self,zero_mul]
  · intro he
    obtain ⟨j,hj,hx⟩ := Mark.eta_onto (B.first i).split (B.first i).amplitude 1
    refine ⟨j,hj,?_⟩
    rw [first_inertia α B use e i hj,Mark.Data.character,hx,mul_one]
    exact sub_ne_zero.mpr (Ne.symm he)

include use in
theorem second_ramifies (i : ι) :
    ramified (B.second i).q (level p (changed α B e)) ↔ e i ≠ 0 := by
  rw [ramified_iff]
  constructor
  · rintro ⟨j,hj,h⟩ he
    apply h
    rw [second_inertia α B use e i hj,he,zero_mul]
  · intro he
    obtain ⟨j,hj,hx⟩ := Mark.eta_onto (B.second i).split (B.second i).amplitude 1
    refine ⟨j,hj,?_⟩
    rw [second_inertia α B use e i hj,Mark.Data.character,hx,mul_one]
    exact he

theorem other_ramifies {q : Nat.Primes} (hq : q ∉ B.selected) :
    ramified q (level p (changed α B e)) ↔ ramified q (level p α) := by
  rw [ramified_iff,ramified_iff]
  exact exists_congr fun j => and_congr_right fun hj =>
    by rw [other_inertia α B e hq hj]

include use

/-- Inertia in a single pair realizes an arbitrary affine function
of its switch coordinate, including every constant. -/
theorem affine (i : ι) (x y : F) :
    ∃ g : North.GQ, ∀ c : ι → F, changed α B c (ofMul g) = x + c i * y := by
  obtain ⟨j,hj,hx⟩ := Mark.eta_onto (B.first i).split (B.first i).amplitude x
  obtain ⟨k,hk,hy⟩ := Mark.eta_onto (B.second i).split (B.second i).amplitude (x+y)
  refine ⟨North.loc (B.first i).q j * North.loc (B.second i).q k, fun c => ?_⟩
  rw [ofMul_mul,map_add,first_inertia α B use c i hj,second_inertia α B use c i hk,
    Mark.Data.character,Mark.Data.character,hx,hy,sub_mul,one_mul,mul_add,
    ← add_assoc,sub_add_cancel]

theorem onto (i : ι) : Surjective (changed α B e) := by
  intro x
  obtain ⟨g,hg⟩ := affine α B use i x 0
  exact ⟨ofMul g,by rw [hg,mul_zero,add_zero]⟩

theorem onto_cyclic (i : ι) : Surjective (encode p (changed α B e)) := by
  intro x
  obtain ⟨g,hg⟩ := onto α B use e i ((ZMod.finEquiv p).symm x.toAdd)
  refine ⟨g.toMul,Multiplicative.toAdd.injective ?_⟩
  change (ZMod.finEquiv p) (changed α B e g) = x.toAdd
  rw [hg,RingEquiv.apply_symm_apply]

variable {c d : ι → Fin p.val}

theorem independent_values (hne : c ≠ d) (a b : F) :
    ∃ g : North.GQ, changed α B c (ofMul g) = a ∧ changed α B d (ofMul g) = b := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  obtain ⟨y,hy⟩ := Pairs.scalar_onto (d i - c i) (sub_ne_zero.mpr (Ne.symm hi)) (b - a)
  obtain ⟨g,hg⟩ := affine α B use i (a-c i*y) y
  refine ⟨g,by rw [hg,sub_add_cancel],?_⟩
  rw [hg,sub_eq_add_neg,add_assoc,add_comm (-(c i * y)),← sub_eq_add_neg,← sub_mul,hy,
    add_sub_cancel]

theorem changed_injective : Injective (changed α B) := by
  intro c d he
  by_contra hne
  obtain ⟨g,hg,hg'⟩ := independent_values α B use hne 0 1
  rw [he,hg'] at hg
  have h := congrArg (ZMod.finEquiv p) hg
  rw [map_one,map_zero] at h
  exact one_ne_zero h

omit use in
abbrev extension := Record.cut (encode p (changed α B e))

variable (lc : LC₁ (𝓝) (fun g => α (ofMul g)))
include lc

omit use in
theorem specialization_lc : IsLocallyConstant (encode p (changed α B e)) :=
  encode_lc p _ (changed_lc α B e lc)

def marked (i : ι) (h : Uses α B) (hα : LC₁ (𝓝) (fun g => α (ofMul g))) :
    Shape (Multiplicative (ZMod p)) :=
  mark _ (specialization_lc α B e hα) (onto_cyclic α B h e i)

def markedLevel (i : ι) (h : Uses α B) (hα : LC₁ (𝓝) (fun g => α (ofMul g))) :
    Shape (Multiplicative (ZMod (p.val ^ (0+1)))) :=
  mark (level p (changed α B e)) (level_lc p _ (changed_lc α B e hα))
    ((MarkedData.levelEquiv p).surjective.comp (onto_cyclic α B h e i))

theorem marked_field (i : ι) : field (marked α B e i use lc) = extension α B e := rfl

theorem level_field (i : ι) : field (markedLevel α B e i use lc) = extension α B e := by
  apply congrArg IntermediateField.fixedField
  ext g
  exact (level_one p _ g).trans (encode_one p _ g).symm

theorem degree (i : ι) : Module.finrank ℚ (extension α B e) = p.val := by
  rw [extension,Record.cut_degree _ (specialization_lc α B e lc),
    MonoidHom.range_eq_top.mpr (onto_cyclic α B use e i),Subgroup.card_top,
    Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]

theorem cyclic (i : ι) : IsCyclic Gal((extension α B e)/ℚ) := by
  obtain ⟨_,_⟩ := Record.cut_galois _ (specialization_lc α B e lc)
  exact isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank ℚ (extension α B e)).trans
    (degree α B use e lc i))

theorem extension_injective : Injective (extension α B) := by
  intro c d he
  by_contra hne
  obtain ⟨g,hg,hg'⟩ := independent_values α B use hne 0 1
  have eq := congrArg IntermediateField.fixingSubgroup he
  rw [extension,extension,Record.cut_fixing _ (specialization_lc α B c lc),
    Record.cut_fixing _ (specialization_lc α B d lc)] at eq
  have hm : g ∈ (encode p (changed α B c)).ker := (encode_one p _ g).mpr hg
  rw [eq,MonoidHom.mem_ker,encode_one,hg'] at hm
  have h := congrArg (ZMod.finEquiv p) hm
  rw [map_one,map_zero] at h
  exact one_ne_zero h

omit use in
theorem discriminant [NumberField (extension α B e)] (q : Nat.Primes) :
    Unram (extension α B e) q ↔ ¬ ramified q (level p (changed α B e)) := by
  rw [Record.unram_iff_ker _ (specialization_lc α B e lc),ramified_iff]
  simp only [not_exists,not_and,not_not,encode_one]

omit use lc in
theorem change_bits (bits : ι → Bool) (g : North.GQ) :
    changed α B (fun i => if bits i then 1 else 0) (ofMul g) =
      α (ofMul g) + ∑ i, ((if bits i then (B.second i).character else
        (B.first i).character) (ofMul g) - (B.first i).character (ofMul g)) := by
  rw [changed_apply]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  cases h : bits i <;> simp

end PrimeSwitch
end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.first_ramifies
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.second_ramifies
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.other_ramifies
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.independent_values
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.level_field
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.degree
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.cyclic
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.extension_injective
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.discriminant
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.change_bits
