import MRField.Release.ScoutMarkReading
import MRField.Release.ScoutMarkPlace

/-!
# The two marked evaluations agree

The two exceptional terms use their chosen local groups. No common
coefficient-field embedding is imposed. Every other place may also
supply whichever prolongation is convenient for the local calculation.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
namespace MRScout.AnyPlace
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic.Relative
open MRScout.UnitGlobal MRScout.UnitLocal
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization ECPoints.Global.Cyclic
open Function Filter Topology
open scoped Classical
variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
local notation "G" => GK K
local notation "σ" => spinK K
local notation "χ" => tateLine K p
variable {z : GK K → GK K → qbarˣ} {ℓ q : ℕ} [Fact ℓ.Prime] [Fact q.Prime]
  {ι : qbar →+* Qpbar ℓ} {κ : qbar →+* Qpbar q}

def term (ι : qbar →+* Qpbar ℓ) (z : G → G → qbarˣ) (r value : ZMod p) : Prop :=
  ∃ (d : Mark.Data K p ι) (w : cycles ((tateLine K p).comp (resK K ι)) (𝓝)),
    compares ι z w.val ∧ Mark.Reads ι d w r value

theorem local_term (odd : 2 < p) (x : cycles χ (𝓝)) (b : G → qbarˣ)
    (lb : IsLocallyConstant b)
    (e : ∀ g h, rootChar p (x.val g h) = z g h / MulBar.d σ b g h)
    {r value : ZMod p} (ht : term ι z r value) :
    evaluate (pointAt (finPlace K ι)) odd ((absoluteConditions K p).cls x) = r * (-value) := by
  obtain ⟨d,w,hw,hh⟩ := ht
  rw [← Mark.evaluate_at ι odd,evaluate,LinearMap.comp_apply,equality ι x w b lb e hw]
  exact Mark.reading ι odd d w r value hh

theorem at_pair (odd : 2 < p) (u : (absoluteConditions K p).H2)
    {v w : FinPlace K} (ne : v ≠ w) (supp : Supported {v,w} u) :
    evaluate (pointAt v) odd u + evaluate (pointAt w) odd u = 0 := by
  let S : Set (FinPlace K) := {v,w}
  let : Fintype S := (show S.Finite from (Set.finite_singleton w).insert v).fintype
  let a : S := ⟨v,by simp [S]⟩
  let b : S := ⟨w,by simp [S]⟩
  have ab : a ≠ b := fun e => ne (congrArg Subtype.val e)
  have all : (Finset.univ : Finset S) = {a,b} := by
    ext t
    obtain ⟨t,ht⟩ := t
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl <;> simp [a,b]
  have eq := absolute_sum S odd u supp
  rw [all,Finset.sum_insert (show a ∉ ({b} : Finset S) by simp [ab]),
    Finset.sum_singleton] at eq
  exact eq

theorem equal (odd : 2 < p) (m : ℕ)
    (h : LC₂ (𝓝) z) (hz : MulBar.Cycle σ z) (kill : ∀ i j, z i j ^ (p^m) = 1)
    (ne : finPlace K ι ≠ finPlace K κ) {old fresh : ZMod p}
    (first : term ι z (-1) old) (second : term κ z 1 fresh)
    (away : ∀ v, v ≠ finPlace K ι → v ≠ finPlace K κ → zeroAt v z) :
    fresh = old := by
  have hp : ∀ v, zeroAt v (fun i j => z i j ^ p) := by
    intro v
    by_cases hi : v = finPlace K ι
    · obtain ⟨_,_,e,_⟩ := first
      exact on_place v hi.symm (UnitLocal.kills ι e)
    by_cases hj : v = finPlace K κ
    · obtain ⟨_,_,e,_⟩ := second
      exact on_place v hj.symm (UnitLocal.kills κ e)
    exact power v (away v hi hj) p
  have ct := hasse odd m (continuous_power h p) (MulBar.power hz p)
    (fun i j => by rw [pow_right_comm,kill,one_pow]) hp
  obtain ⟨b,lb,h1,h2,h3⟩ := peel h hz ct
  obtain ⟨x,lx,cx,hx⟩ := UnitGlobal.read _ h1 h2 h3
  let t : cycles χ (𝓝) := ⟨x,mem_cycles.mpr ⟨lx,cx⟩⟩
  have supp : Supported {finPlace K ι,finPlace K κ} ((absoluteConditions K p).cls t) := by
    intro l _ i hi
    exact zero odd t b lb hx (away _ (fun e => hi (by simp [e])) (fun e => hi (by simp [e])))
  have eq := at_pair odd _ ne supp
  rw [local_term odd t b lb hx first,local_term odd t b lb hx second,neg_one_mul,neg_neg,
    one_mul,← sub_eq_add_neg,sub_eq_zero] at eq
  exact eq.symm

end MRScout.AnyPlace
#print axioms MRScout.AnyPlace.local_term
#print axioms MRScout.AnyPlace.at_pair
#print axioms MRScout.AnyPlace.equal

