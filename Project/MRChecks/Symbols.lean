import MRChecks.Primitive
import Mathlib.Data.ZMod.Basic

/-!
# The two local symbols

A local reciprocity formula is used only for an unramified top
coordinate with zero differential on the decomposition group. This
test uses the actual restriction, before passing to any quotient.
The same choice of top coefficient and normalization reads both
Frobenius elements.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Symbols
open MRChecks.Cochains MRChecks.Primitive

variable {p : ℕ} {G A D Place I : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]
    [Module (ZMod p) A] [AddCommGroup D] [AddCommGroup I]
    {C Z : Place → Type} [∀ i, AddCommGroup (C i)] [∀ i, AddCommGroup (Z i)]
    (proj : A →+ D) (loc : ∀ i, (G → G → D) →+ C i) (inv : ∀ i, C i → I)
    (obs : ∀ i, (G → G → D) →+ Z i) (desc : (G → A) → Prop) (ψ : G → ZMod p)
    (v w : Place) (incl : ZMod p →+ I)

def term (b : G → A) : G → G → D := fun g h => proj (psiCup ψ b g h)

structure Pair where
  value : A →+ ZMod p
  tau : Place → G
  frob : Place → G
  source : ψ (tau v) = -1
  target : ψ (tau w) = 1
  decomp : Place → Set G
  locality : ∀ i u, (∀ g ∈ decomp i, ∀ h ∈ decomp i, u g h = 0) → loc i u = 0
  away : ∀ i, i ≠ v → i ≠ w → ∀ g ∈ decomp i, ψ g = 0
  admissible : (G → ZMod p) → Prop
  ok : admissible ψ
  symbol : ∀ i, i = v ∨ i = w → ∀ (a : G → ZMod p), admissible a →
    (∀ g h, a (g*h) = a g + a h) → ∀ b, desc b →
    obs i (fun g h => proj (d1 b g h)) = 0 →
    inv i (loc i (term proj a b)) = incl (a (tau i) * value (b (frob i)))

variable (R : Pair proj loc inv obs desc ψ v w incl)

def read (b : G → A) (i : Place) := R.value (b (R.frob i))

include R

theorem elsewhere (b : G → A) (i : Place) (lo : i ≠ v) (hi : i ≠ w) :
    loc i (term proj ψ b) = 0 := by
  apply R.locality
  intro g hg h _
  rw [term,psiCup,R.away i lo hi g hg,zero_smul,map_zero]

theorem signs (ha : ∀ g h, ψ (g*h) = ψ g + ψ h)
    (u : G → G → A) (b : G → A) (sol : Solves desc u b)
    (van : ∀ i, obs i (fun g h => proj (u g h)) = 0) :
    inv v (loc v (term proj ψ b)) = -incl (read proj loc inv obs desc ψ v w incl R b v) ∧
    inv w (loc w (term proj ψ b)) = incl (read proj loc inv obs desc ψ v w incl R b w) := by
  have raw (i) : obs i (fun g h => proj (d1 b g h)) = 0 := by
    simpa only [sol.2] using van i
  constructor
  · rw [R.symbol v (.inl rfl) ψ R.ok ha b sol.1 (raw v),R.source,neg_mul,one_mul,map_neg]
    rfl
  · rw [R.symbol w (.inr rfl) ψ R.ok ha b sol.1 (raw w),R.target,one_mul]
    rfl

end MRChecks.Symbols
#print axioms MRChecks.Symbols.elsewhere
#print axioms MRChecks.Symbols.signs
