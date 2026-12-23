import MRField.Configured
import MRField.PoolExtension
import MRField.Release.QACornerFrobenius
import MRField.Release.QACornerGeometry
import MRField.Release.QACornerArithmetic

/-! # A common reserve for the two lifting problems

The finite set and the splitting field can be fixed before sampling.
An arbitrary preassigned normal overfield and finite list of places
may be included. Enlarging the retained list preserves Support.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8200
namespace QACorner
open MRField MRField.Arch MRField.Auxiliary
open OAI.NumberTheory.Transcendence Arith Arith.Local Filter
open scoped Classical
variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k)
    {p m n : ℕ} [hp : Fact p.Prime]
    {K : IntermediateField ℚ ℂ} [NumberField K] {h : number k ≤ K}
    (s : Setup h (p^(m+1)))
local notation "K₀" => number k
local notation "Π" => FinPlace K₀

def Suitable (A : SAV.AbVar k) (p : ℕ) (v : FinPlace (number k)) : Prop :=
  Good.sound A p v.resPrime ∧ Good.Frobenius A p v.resPrime

theorem exceptions (p : ℕ) [Fact p.Prime] : {v : Π | ¬ Suitable A p v}.Finite := by
  have ht : Tendsto (fun v : Π => v.resPrime) cofinite cofinite :=
    fun _ hs => Set.Finite.preimage' hs fun r _ =>
      (FinPlace.finite_resPrime K₀ r.val).subset fun _ h => congrArg Subtype.val h
  exact eventually_cofinite.mp (ht.eventually (Good.eventually_frobenius A p))

def splitGroup (A : SAV.AbVar k) (p n : ℕ) : Subgroup (GK (number k)) :=
  (Ambient.fixesAll (pointAction A k) (MRField.killed (p^n) (Geom A))).comap
    (group k).symm.toMonoidHom

omit [Fact p.Prime] in
instance split_normal : (splitGroup A p n).Normal where
  conj_mem g hg a := by
    let ρ := pointAction A k
    have fix : Kummer.splitAt A p n ((group k).symm g) := hg
    change Kummer.splitAt A p n ((group k).symm (a*g*a⁻¹))
    intro x hx
    rw [map_mul,map_mul,map_inv,map_mul,map_mul,end_mul,end_mul]
    have eq := fix (ρ.act ((group k).symm a)⁻¹ x) (by rw [← map_nsmul,hx,map_zero])
    change ρ.act ((group k).symm a)
      (ρ.act ((group k).symm g) (ρ.act ((group k).symm a)⁻¹ x)) = x
    rw [eq,← end_mul,← map_mul,mul_inv_cancel,map_one]
    rfl

theorem split_open : IsOpen (splitGroup A p n : Set (GK K₀)) := by
  have : Finite (MRField.killed (p^n) (Geom A)) :=
    (SAV.PowAPI.finite A (AlgebraicClosure k) (pow_pos hp.out.pos n)).to_subtype
  exact (Ambient.fixes_open (pointAction A k) (MRField.killed (p^n) (Geom A))).preimage
    (Arch.continuous_back k)

structure Ready (n : ℕ) : Prop where
  good : ∀ v ∉ s.S, Suitable A p v
  split : GKrel (number k) K ≤ splitGroup A p n

theorem choose [(GKrel (number k) K).Normal] (h : number k ≤ K) (p m n : ℕ)
    [Fact p.Prime] (extra : Finset Π) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (hl : K₀ ≤ L)
      (d : Setup hl (p^(m+1))), K ≤ L ∧ extra ⊆ d.S ∧ Ready A d n := by
  let H := GKrel K₀ K ⊓ splitGroup A p n
  have op : IsOpen (H : Set (GK K₀)) := isOpen_GKrel.inter (split_open A)
  obtain ⟨B,hB,le,eq⟩ := exists_GKrel_eq H op
  have : (GKrel K₀ B).Normal := by rw [eq]; unfold H; infer_instance
  obtain ⟨L,hL,hl,d,sub,hs⟩ := Auxiliary.chosen le (p^(m+1))
    (extra ∪ (exceptions A p).toFinset)
  have b : GKrel K₀ L ≤ H := (GKrel_antitone sub).trans eq.le
  refine ⟨L,hL,hl,d,(GKrel_le_iff hl).mp (b.trans inf_le_left),
    Finset.subset_union_left.trans hs,?_,b.trans inf_le_right⟩
  intro v hv
  by_contra no
  exact hv (hs (Finset.mem_union.mpr (.inr ((exceptions A p).mem_toFinset.mpr no))))

include s in
theorem support_of_setup (odd : 2 < p) {S : Set Π} (sub : ∀ v ∈ s.S, v ∈ S) :
    Support S p := by
  refine ⟨odd,fun v hv dv => s.fixed.regular.tame v (fun h => hv (sub v h))
      (dv.trans (dvd_pow_self _ (Nat.succ_ne_zero m))),s.u,s.fixed.clear,?_⟩
  intro v hv hu
  exact s.fixed.out (v := v) (fun h => hv (sub v h)) hu

end QACorner
#print axioms QACorner.exceptions
#print axioms QACorner.split_normal
#print axioms QACorner.split_open
#print axioms QACorner.choose
#print axioms QACorner.support_of_setup
