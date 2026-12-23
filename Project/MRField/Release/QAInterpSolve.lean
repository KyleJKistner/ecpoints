import MRField.Release.QAInterpDetection
import MRField.EndoBound

/-! Surjectivity of Frobenius minus one on delta-primary points.
A bounded fixed group bounds the cokernel on each finite layer.
Independent division lifts would produce too many cokernel classes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace QAInterp
open MRField MRField.Orbit
open scoped Classical
section
variable {M : Type} [AddCommGroup M] (D T : AddMonoid.End M)

def fixedPrimary : Set M := {y | (∃ n : ℕ, y ∈ level D n) ∧ T y = 0}

theorem solve_first (comm : Commute T D) (sur : Function.Surjective D)
    (fin : ∀ n, Finite (level D n)) (bound : (fixedPrimary D T).Finite)
    {x : M} (hx : D x = 0) :
    ∃ (n : ℕ) (y : M), y ∈ level D n ∧ T y = x := by
  let B := fixedPrimary D T
  have : Finite B := bound.to_subtype
  let n := Nat.card B + 1
  let L := level D n
  have : Finite L := fin n
  let t : L →+ L := level.map n T (fun v => DFunLike.congr_fun comm.eq v)
  let into (y : t.ker) : B :=
    ⟨y.val.val,⟨n,y.val.prop⟩,congrArg Subtype.val (show t y.val = 0 from y.prop)⟩
  have small : Nat.card (L ⧸ t.range) < n := by
    rw [Isogeny.coker_card]
    exact Nat.lt_succ_of_le (Nat.card_le_card_of_injective into fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun v : B => v.val) h)))
  have ex (i : Fin n) : ∃ y : L, (D ^ i.val) y.val = x := by
    obtain ⟨z,hz⟩ := level.surj D i.val sur x
    refine ⟨⟨z,level.mono D (show i.val + 1 ≤ n from i.isLt) ?_⟩,hz⟩
    rw [level.mem,pow_succ',end_mul,hz,hx]
  choose y hy using ex
  let q := QuotientAddGroup.mk' t.range
  by_contra h
  have sep {i j : Fin n} (lt : i.val < j.val) (e : q (y j) = q (y i)) : False := by
    obtain ⟨w,hw⟩ : y j - y i ∈ t.range := QuotientAddGroup.eq_iff_sub_mem.mp e
    have he : T w.val = (y j).val - (y i).val := congrArg Subtype.val hw
    have zi : (D ^ j.val) (y i).val = 0 := by
      apply (level.mem D j.val).mp
      apply level.mono D (show i.val + 1 ≤ j.val from lt)
      rw [level.mem,pow_succ',end_mul,hy,hx]
    refine h ⟨n,(D ^ j.val) w.val,?_,?_⟩
    · rw [level.mem,← end_mul,← pow_add,add_comm,pow_add,end_mul,
        (level.mem D n).mp w.prop,map_zero]
    rw [← end_mul,(comm.pow_right j.val).eq,end_mul,he,map_sub,zi,sub_zero,hy]
  have injective : Function.Injective (fun i => q (y i)) := by
    intro i j e
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (sep h e.symm).elim
    · exact Fin.ext h
    exact (sep h e).elim
  have le := Nat.card_le_card_of_injective _ injective
  rw [Nat.card_fin] at le
  exact (not_lt_of_ge le) small

theorem solve_primary (comm : Commute T D) (sur : Function.Surjective D)
    (fin : ∀ n, Finite (level D n)) (bound : (fixedPrimary D T).Finite)
    {x : M} {m : ℕ} (hx : x ∈ level D m) :
    ∃ (n : ℕ) (y : M), y ∈ level D n ∧ T y = x := by
  induction m generalizing x with
  | zero =>
    rw [level.zero,AddSubgroup.mem_bot] at hx
    exact ⟨0,0,AddSubgroup.zero_mem _,(map_zero _).trans hx.symm⟩
  | succ m ih =>
    have dx : D x ∈ level D m := by
      rwa [level.mem,← end_mul,← pow_succ]
    obtain ⟨a,u,hu,eu⟩ := ih dx
    obtain ⟨v,hv⟩ := sur u
    have tv : v ∈ level D (a+1) := by
      rw [level.mem,pow_succ,end_mul,hv]
      exact hu
    have elt : D (x - T v) = 0 := by
      rw [map_sub,← end_mul D T,← comm.eq,end_mul,hv,eu,sub_self]
    obtain ⟨b,w,hw,ew⟩ := solve_first D T comm sur fin bound elt
    exact ⟨max b (a+1),w+v,AddSubgroup.add_mem _ (level.mono D (le_max_left ..) hw)
      (level.mono D (le_max_right ..) tv),by rw [map_add,ew,sub_add_cancel]⟩

end
end QAInterp
#print axioms QAInterp.solve_first
#print axioms QAInterp.solve_primary
