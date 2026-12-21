import Bridge.PrimeGenerator

/-!
# Compatibility of the normalized traces

After passing to any common finite coefficient ring the two trace
functionals at neighboring levels are homotopic, so agree on cycles.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4800
namespace ECPoints.Global.Prime
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open Arithmetic (Bottom supQ)
open Procyclic Selmer Selmer.Primitive ScalarRealization ArithDual
open Function Filter Topology
attribute [local instance] factInterp

variable {s : Set Nat.Primes} {p : Nat.Primes} {r : ℕ} (hp : p ∈ s)
  (e : Embeddings) (θ : ZMod (p.val ^ r) →+* ZMod p)

variable (M : Marks s)

local notation "A₀" => sites e M
local notation "H₀" => globalConditions hp
local notation "L₀" => localConditions e hp
local notation "W" => powerCharacter hp r
local notation "X" => character hp


open ArithInv Boundary
section
variable {Γ S E : Type*} [Group Γ] [CommRing E] [Finite E]
    {N : Γ → Filter Γ} {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)}
    [Fintype S] [DecidableEq S] {n m : ℕ} [NeZero m]
    {ω : Γ →* ZMod n} {η : Γ →* ZMod m}
    (hn : 0 < n) (hm : 0 < m) (T : MixedTrace.Data A ω N O)
    (ψ : ZMod n →+* ZMod m) (φ : ZMod m →+* E)
    {v : S} (a : MixedTrace.cycles (ω.comp (A.loc v)) (O v))
    {b : MixedTrace.cycles (η.comp (A.loc v)) (O v)}

theorem homotopy_of_values (eq : ψ.toMonoidHom.comp ω = η)
    (gen : Spans A η N O (A.atPlace v b.val))
    (lift : ∀ g h, ψ (a.val g h) = b.val g h)
    (one : T.inv v a = 1) (U : MixedTrace.Data A η N O) (one' : U.inv v b = 1) :
    Homotopic A (φ.toMonoidHom.comp η) N O (T.trace hn (φ.comp ψ)) (U.trace hm φ) := by
  subst η
  have same : project ψ a = b := Subtype.ext (funext₂ lift)
  exact Spans.canonical hn hm T ψ φ a gen
    (by rw [reduceH2_apply, same]; rfl) one U one'

end

variable [Fintype s] (odd : 2 < p.val) (v : s)

local notation "a" => generator hp e M odd v

def normalized (n : ℕ) :
    MixedTrace.Data (A₀) (powerCharacter hp (n+1)) (𝓝) (fun _ => 𝓝) :=
  (canonical_at hp e (residue p (n+1) (Nat.succ_pos _)) M (Nat.succ_pos _) odd
    v ((a) n) (generator_one hp e M odd v n)).choose

local notation "T" => normalized hp e M odd v

theorem normalized_one (n : ℕ) : ((T) n).inv v ((a) n) = 1 :=
  (canonical_at hp e (residue p (n+1) (Nat.succ_pos _)) M (Nat.succ_pos _) odd
    v ((a) n) (generator_one hp e M odd v n)).choose_spec.1

theorem normalized_spans (n : ℕ) :
    Spans (A₀) (powerCharacter hp (n+1)) (𝓝) (fun _ => 𝓝) ((A₀).atPlace v ((a) n).val) :=
  (mixed_control hp e (residue p _ (Nat.succ_pos n)) M (Nat.succ_pos _) odd).spans_at
    (step _) (invariant e hp odd) (global_sum e hp odd) (scalar_exact e hp odd M)
    (scalar_CD (H₀) (bound_cd hp odd (Set.toFinite s))) v ((a) n)
    (generator_one hp e M odd v n)

theorem normalized_exact (n : ℕ)
    (x : ∀ w : s, ArithInv.H2 ((powerCharacter hp (n+1)).comp ((A₀).loc w)) (𝓝)) :
    (∑ w, classInv ((T) n) w (x w) = 0) ↔
      ∃ y : ArithInv.H2 (powerCharacter hp (n+1)) (𝓝),
        ∀ w, ArithInv.restriction ((T) n).cont (powerCharacter hp (n+1)) w y = x w := by
  classical
  exact Spans.exact ((T) n) (MixedTrace.zmod (pow_pos p.property.pos _))
    (normalized_spans hp e M odd v n) (normalized_one hp e M odd v n) x

theorem normalized_compatible (n : ℕ) {E : Type*} [CommRing E] [Finite E]
    (φ : ZMod (p.val ^ (n+1)) →+* E) :
    Homotopic (A₀) (φ.toMonoidHom.comp (powerCharacter hp (n+1))) (𝓝) (fun _ => 𝓝)
      (((T) (n+1)).trace (pow_pos p.property.pos _) (φ.comp (digit p (n+1))))
      (((T) n).trace (pow_pos p.property.pos _) φ) := by
  classical
  exact homotopy_of_values _ _ ((T) (n+1)) (digit p (n+1)) φ ((a) (n+1))
    (MonoidHom.ext (digit_power hp (n+1))) (normalized_spans hp e M odd v n)
    (generator_step hp e M odd v n) (normalized_one hp e M odd v (n+1))
    ((T) n) (normalized_one hp e M odd v n)

end ECPoints.Global.Prime

#print axioms ECPoints.Global.Prime.normalized_exact
#print axioms ECPoints.Global.Prime.normalized_compatible
