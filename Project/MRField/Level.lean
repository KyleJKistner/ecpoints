import MRField.Kummer
import OAI.NumberTheory.ShaAV.Poincare.Torsion

/-!
# Finite coefficient levels and their transition maps
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

variable {M N G : Type} [AddCommGroup M] [AddCommGroup N] [Group G] [TopologicalSpace G]
  (D : AddMonoid.End M) (n : ℕ)

def level : AddSubgroup M := (D ^ n).ker

namespace level

theorem mem {x : M} : x ∈ level D n ↔ (D ^ n) x = 0 := Iff.rfl

theorem one : level D 1 = D.ker := by rw [level,pow_one]

theorem zero : level D 0 = ⊥ := by
  ext x
  rw [mem,pow_zero,AddMonoid.End.one_apply,AddSubgroup.mem_bot]

theorem mono {b n : ℕ} (hb : b ≤ n) : level D b ≤ level D n := by
  intro x hx
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hb
  rw [mem,pow_add,end_mul,(mem D _).mp hx,map_zero]

theorem surj (hs : Function.Surjective D) : Function.Surjective (D ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact Function.surjective_id
  | succ n ih =>
    rw [pow_succ]
    exact ih.comp hs

def reduce (m : ℕ) : level D (n + m) →+ level D n where
  toFun x := ⟨(D ^ m) x.val,by
    rw [mem,← end_mul,← pow_add]
    exact x.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem reduce_surj (m : ℕ) (hs : Function.Surjective D) :
    Function.Surjective (reduce D n m) := by
  intro x
  obtain ⟨y,hy⟩ := surj D m hs x.val
  exact ⟨⟨y,by rw [mem,pow_add,end_mul,hy]; exact x.property⟩,Subtype.ext hy⟩

theorem size (hs : Function.Surjective D) : Nat.card (level D n) = Nat.card D.ker ^ n := by
  induction n with
  | zero =>
    rw [zero,pow_zero]
    exact Nat.card_unique
  | succ n ih =>
    have e : level D (n+1) = ((D ^ n : AddMonoid.End M).comp D).ker := by
      rw [level,pow_succ]; rfl
    rw [e,pow_succ',← ih]
    exact card_ker_comp D (D ^ n) hs

variable {D} {E : AddMonoid.End N} {ρ : DiscreteAction G M}

def map (f : M →+ N) (hf : ∀ x, f (D x) = E (f x)) : level D n →+ level E n :=
  (f.comp (level D n).subtype).codRestrict _ fun x => by
    have h (m : ℕ) : (E ^ m) (f x.val) = f ((D ^ m) x.val) := by
      induction m with
      | zero => rw [pow_zero,pow_zero]; rfl
      | succ m ih => rw [pow_succ',pow_succ',end_mul,end_mul,ih,hf]
    change (E ^ n) (f x.val) = 0
    rw [h,(mem _ _).mp x.property,map_zero]

def action (hs : ρ.stable D) : DiscreteAction G (level D n) where
  act :=
    { toFun g := map n (ρ.act g) (fun x => DFunLike.congr_fun (hs g).eq x)
      map_one' := by
        apply AddMonoidHom.ext
        intro x
        apply Subtype.ext
        change ρ.act 1 x.val = x.val
        rw [map_one]; rfl
      map_mul' g t := by
        apply AddMonoidHom.ext
        intro x
        apply Subtype.ext
        change ρ.act (g*t) x.val = _
        rw [map_mul]; rfl }
  lc x := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (ρ.lc x.val) g] with t ht
    exact Subtype.ext ht

end level

namespace Division
variable {D} {ρ : DiscreteAction G M} (T : Division ρ D) (hs : ρ.stable D)

def cocycle (n : ℕ) (g : G) : level D n := ⟨T.z n g,T.torsion hs n g⟩

theorem crosses (n : ℕ) : (level.action n hs).crossed (T.cocycle hs n) := by
  refine ⟨?_,fun g t => Subtype.ext ((T.crossed n).2 g t)⟩
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (T.crossed n).1 g] with t ht
  exact Subtype.ext ht

theorem reduction (n m : ℕ) (g : G) :
    level.reduce D n m (T.cocycle hs (n+m) g) = T.cocycle hs n g := by
  apply Subtype.ext
  change (D ^ m) (T.z (n+m) g) = T.z n g
  induction m with
  | zero => rw [pow_zero]; rfl
  | succ m ih => rw [pow_succ,end_mul,← Nat.add_assoc,T.compatible hs,ih]

end Division
end MRField
#print axioms MRField.level.size
#print axioms MRField.Division.reduction
