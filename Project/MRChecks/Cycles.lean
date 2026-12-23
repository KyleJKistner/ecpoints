import MRChecks.Residual
import Mathlib.Data.Fintype.Pi

/-!
# Fixed vectors in a permutation basis

A scalar acting by a cycle of length k gives the equation which transfers
the next coordinate by γ, including the final transfer to the first.
The statement about lifting is natural in any intertwining map.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Cycles

variable {V W : Type} {k : ℕ}

abbrev Row (γ : V → V) (hk : 0 < k) :=
  {x : Fin k → V // ∀ i : Fin k, x ⟨(i.val+1)%k,Nat.mod_lt _ hk⟩ = γ (x i)}

abbrev Fixed (γ : V → V) (k : ℕ) := {x : V // γ^[k] x = x}

theorem path (γ : V → V) (hk : 0 < k) (x : Row γ hk) (i : ℕ) :
    x.val ⟨i%k,Nat.mod_lt _ hk⟩ = γ^[i] (x.val ⟨0,hk⟩) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := x.property ⟨i%k,Nat.mod_lt _ hk⟩
    rw [Function.iterate_succ_apply',← ih]
    simpa only [Nat.mod_add_mod] using h

def first (γ : V → V) (hk : 0 < k) (x : Row γ hk) : Fixed γ k :=
  ⟨x.val ⟨0,hk⟩,by simpa using (path γ hk x k).symm⟩

def expand (γ : V → V) (hk : 0 < k) (v : Fixed γ k) : Row γ hk :=
  ⟨fun i => γ^[i.val] v.val,by
    intro i
    change γ^[(i.val+1)%k] v.val = γ (γ^[i.val] v.val)
    rw [← Function.iterate_succ_apply' γ i.val v.val]
    change γ^[(i.val+1)%k] v.val = γ^[i.val+1] v.val
    by_cases e : i.val+1 = k
    · rw [e,Nat.mod_self,Function.iterate_zero_apply,v.property]
    · rw [Nat.mod_eq_of_lt (show i.val + 1 < k by omega)]⟩

def cycle (γ : V → V) (hk : 0 < k) : Row γ hk ≃ Fixed γ k where
  toFun := first γ hk
  invFun := expand γ hk
  left_inv := by
    intro x
    apply Subtype.ext
    funext i
    change γ^[i.val] (x.val ⟨0,hk⟩) = x.val i
    simpa only [Nat.mod_eq_of_lt i.isLt] using (path γ hk x i.val).symm
  right_inv := fun _ => rfl

theorem count (γ : V → V) (hk : 0 < k) (t : ℕ) :
    Nat.card (Fin t → Row γ hk) = Nat.card (Fixed γ k)^t := by
  rw [Nat.card_fun, Nat.card_congr (cycle γ hk),Nat.card_fin]

variable (γ : V → V) (δ : W → W) (q : V → W)
    (e : ∀ x, q (γ x) = δ (q x))

def project (e : ∀ x, q (γ x) = δ (q x)) (hk : 0 < k) (x : Row γ hk) : Row δ hk :=
  ⟨fun i => q (x.val i),fun i => (congrArg q (x.property i)).trans (e _)⟩

def reduce (e : ∀ x, q (γ x) = δ (q x)) (k : ℕ) (x : Fixed γ k) : Fixed δ k :=
  ⟨q x.val,by rw [← Function.Semiconj.iterate_right e k x.val,x.property]⟩

theorem lift (hk : 0 < k) {t : ℕ} (ht : 0 < t) :
    Function.Surjective (fun x : Fin t → Row γ hk => fun i => project γ δ q e hk (x i)) ↔
    Function.Surjective (reduce γ δ q e k) := by
  constructor
  · intro h y
    obtain ⟨x,hx⟩ := h (fun _ => expand δ hk y)
    exact ⟨first γ hk (x ⟨0,ht⟩),congrArg (first δ hk) (congrFun hx ⟨0,ht⟩)⟩
  · intro h y
    choose v hv using fun i => h (first δ hk (y i))
    refine ⟨fun i => expand γ hk (v i),?_⟩
    funext i
    apply (cycle δ hk).injective
    exact hv i

end MRChecks.Cycles
#print axioms MRChecks.Cycles.count
#print axioms MRChecks.Cycles.lift
