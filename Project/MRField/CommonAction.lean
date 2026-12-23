import MRField.EndoBound
import MRField.QuotientLevel

/-!
# Simultaneous readings of the action on changed lattices

An endomorphism of the original level commuting with D^b and preserving
all the kernels can be used to compare readings at every quotient.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 660000
namespace MRField.Isogeny
open MRField
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
  {ρ : DiscreteAction G M} {D : AddMonoid.End M}
  (hd : ρ.stable D) (n b : ℕ)

def step (D : AddMonoid.End M) (n b : ℕ) : level D n →+ level D n :=
  level.map n (D^b) fun x => DFunLike.congr_fun ((Commute.refl D).pow_left b).eq x

theorem step_card (D : AddMonoid.End M) [Finite D.ker] :
    Nat.card (step D n b).ker ≤ Nat.card (level D b) := by
  have := LiftGap.finite_levels D b
  let f : (step D n b).ker → level D b :=
    fun x => ⟨x.val.val,congrArg Subtype.val (show step D n b x.val = 0 from x.prop)⟩
  apply Nat.card_le_card_of_injective f
  exact fun _ _ he => Subtype.ext (Subtype.ext (by have e := congrArg Subtype.val he; exact e))

theorem Kernel.iterate {l : ℕ} (N : Kernel ρ D l) {x : M} (hx : x ∈ N.C) :
    (D^b) x ∈ N.C := by
  induction b with
  | zero => rw [pow_zero]; exact hx
  | succ b ih => rw [pow_succ',end_mul]; exact N.step ih

def operators (ρ : DiscreteAction G M) (D : AddMonoid.End M) (n b : ℕ) :
    AddSubgroup (level D n →+ level D n) where
  carrier := { f | (∀ x, f (step D n b x) = step D n b (f x)) ∧
    ∀ l (N : Kernel ρ D l) (x : level D n), x.val ∈ N.C → (f x).val ∈ N.C }
  zero_mem' := ⟨fun _ => (map_zero _).symm,fun _ _ _ _ => AddSubgroup.zero_mem _⟩
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    exact ⟨fun x => (congrArg₂ (·+·) (hf x) (hg x)).trans (map_add _ _ _).symm,
      fun l N x hx => N.C.add_mem (hf' l N x hx) (hg' l N x hx)⟩
  neg_mem' := by
    rintro f ⟨hf,hf'⟩
    exact ⟨fun x => (congrArg Neg.neg (hf x)).trans (map_neg _ _).symm,
      fun l N x hx => N.C.neg_mem (hf' l N x hx)⟩

theorem step_mem (f : level D n →+ level D n) (hf : f ∈ operators ρ D n b) :
    (step D n b).comp f ∈ operators ρ D n b :=
  ⟨fun x => congrArg (step D n b) (hf.1 x),fun l N x hx => N.iterate b (hf.2 l N x hx)⟩

def reading (hd : ρ.stable D) (g : G) : operators ρ D n b :=
  ⟨(level.action n hd).act g,
    fun x => Subtype.ext (DFunLike.congr_fun (hd.pow b g).eq x.val),
    fun _ N _ hx => N.stable g hx⟩

abbrev Keys (ρ : DiscreteAction G M) (D : AddMonoid.End M) (n b : ℕ) :=
  symbols (step D n b) (operators ρ D n b) (step_mem n b)

def key (hd : ρ.stable D) (g : G) : Keys ρ D n b :=
  QuotientAddGroup.mk' _ (reading n b hd g)

theorem key_bound (ρ : DiscreteAction G M) (D : AddMonoid.End M) [Finite D.ker] :
    Nat.card (Keys ρ D n b) ≤ Nat.card (level D b) ^ Nat.card (level D b) := by
  have := LiftGap.finite_levels D n
  have := LiftGap.finite_levels D b
  have h := step_card n b D
  exact (symbol_bound (step D n b) (operators ρ D n b) (fun _ hf => hf.1) (step_mem n b)).trans
    ((Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right Nat.card_pos h))

end MRField.Isogeny
#print axioms MRField.Isogeny.key_bound
