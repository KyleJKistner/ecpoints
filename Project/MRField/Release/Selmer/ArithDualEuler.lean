import MRField.Release.Selmer.ArithDualEulerRank
import MRField.Release.Selmer.ArithDualEulerRow
import MRField.Release.Selmer.ArithDualTrace

/-!
# Removing the top Poitou–Tate assumption using Euler characteristics

Suppose global H⁰ vanishes. For a self-dual plane over ℚ with odd
complex conjugation, the usual Euler formulas give h¹ = h² + 1
globally and h¹ = 2h² + 2 for the sum of finite local groups. The
argument works with a general defect and even with the one-sided
inequality obtained by eliminating it. The same bound upgrades the
injective half of compact duality to a perfect pairing.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithDual
open Filter Primitive Boundary Bar ResidualRows ContinuousFibre
  ContinuousTail ResidualSplitting ScalarRealization.Compact Subcomplex Module

variable {k W Γ S : Type*} [Field k] [AddCommGroup W] [Module k W] [Group Γ]
  {N : Γ → Filter Γ} {A : Sites Γ S} {L : Γ →* Module.End k W}
  {O : ∀ v, A.D v → Filter (A.D v)} (G : Diagram A L N O)
  {χ : Γ →* k} {tr : A.Top k →ₗ[k] k} (kill : Descends A χ tr N O)

def traceClass : H3 A χ N O →ₗ[k] k :=
  ((B A χ N O).comap (Z A χ N O).subtype).liftQ (tr ∘ₗ (Z A χ N O).subtype)
    (fun _ h => zero_on_B kill h)

theorem traceClass_injective (detect : ∀ z ∈ Z A χ N O, tr z = 0 → z ∈ B A χ N O) :
    Function.Injective (traceClass kill) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  obtain ⟨y,rfl⟩ := ((B A χ N O).comap (Z A χ N O).subtype).mkQ_surjective x
  rw [Submodule.mem_bot,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact detect _ y.property hx

variable [StarRing k] [TrivialStar k] {f : Translation.Form k W}
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)

def post {D X Y : Type*} [AddCommGroup D] [Module k D]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (t : D →ₗ[k] k) (b : X →ₗ[k] Y →ₗ[k] D) : X →ₗ[k] Y →ₗ[k] k where
  toFun x := t ∘ₗ b x
  map_add' x y := by rw [map_add,LinearMap.comp_add]
  map_smul' r x := by rw [map_smul,LinearMap.comp_smul]; rfl

omit [StarRing k] [TrivialStar k] in
theorem perfect_of_post {D X Y : Type*} [AddCommGroup D] [Module k D]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] {P : Prop}
    (t : D →ₗ[k] k) (b : X →ₗ[k] Y →ₗ[k] D)
    (ht : Function.Injective t) (hb : Function.Injective b)
    (h : P ∧ Function.Surjective (post t b)) : P ∧ Function.Bijective b := by
  refine ⟨h.1,hb,fun φ => ?_⟩
  obtain ⟨z,hz⟩ := h.2 (t ∘ₗ φ)
  exact ⟨z,LinearMap.ext fun x => ht (LinearMap.congr_fun hz x)⟩

def traced : CompactH2 G →ₗ[k] PlaceH1 L N →ₗ[k] k :=
  post (traceClass kill) (compactCup G sim)

theorem traced_injective (detect : ∀ z ∈ Z A χ N O, tr z = 0 → z ∈ B A χ N O)
    (pt : Function.Injective (compactCup G sim)) : Function.Injective (traced G kill sim) := by
  intro x y h
  apply pt
  apply LinearMap.ext
  intro z
  exact traceClass_injective kill detect (LinearMap.congr_fun h z)

variable [FiniteDimensional k (LocalH1 A L O)] [FiniteDimensional k (PlaceH1 L N)]
  [FiniteDimensional k (H2 G)] [FiniteDimensional k (∀ v, LocalH2 G v)]
  (detect : ∀ z ∈ Z A χ N O, tr z = 0 → z ∈ B A χ N O)
  (pt : Function.Injective (compactCup G sim))
  (tate : Function.Injective (localAdjoint G.action kill sim))

set_option maxHeartbeats 650000 in
include detect pt tate in
theorem duality_of_euler
    (bound : 2 * (finrank k (PlaceH1 L N) + finrank k (∀ v, LocalH2 G v)) ≤
      2 * finrank k (H2 G) + finrank k (LocalH1 A L O)) :
    Function.Surjective (restrictionH2 G) ∧ Function.Bijective (compactCup G sim) := by
  apply perfect_of_post (traceClass kill) (compactCup G sim) (traceClass_injective kill detect) pt
  exact onto_by_euler (connecting G) (projection G) (restrictionH2 G)
    (localAdjoint G.action kill sim) tate (connecting_isotropic G sim kill)
    (projection_connecting G) (projection_lift G) (traced G kill sim)
    (traced_injective G kill sim detect pt) bound

include detect pt tate in
theorem duality_of_defect (m : ℕ)
    (hglob : finrank k (PlaceH1 L N) = finrank k (H2 G) + m)
    (hloc : finrank k (LocalH1 A L O) = 2 * (finrank k (∀ v, LocalH2 G v) + m)) :
    Function.Surjective (restrictionH2 G) ∧ Function.Bijective (compactCup G sim) := by
  apply duality_of_euler G kill sim detect pt tate
  omega

end Selmer.ArithDual
#print axioms Selmer.ArithDual.traced_injective
#print axioms Selmer.ArithDual.duality_of_euler
#print axioms Selmer.ArithDual.duality_of_defect
