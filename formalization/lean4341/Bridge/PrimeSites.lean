import Bridge.GKSOrdinary
import Bridge.DetectionLoc
import Bridge.GKSFields
import Bridge.UnramifiedFrobenius

/-!
# Rational places with literal local groups and arbitrary embeddings

Keep the primes themselves as indices. Use the Galois group of
the algebraic closure of the completion, with arithmetic Frobenius
and inertia in the RankCircuits convention.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7800

namespace ECPoints.Global.Prime
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open scoped Topology
attribute [local instance] factInterp

abbrev Embeddings := ∀ q : Nat.Primes, qbar →+* Qpbar q

structure Marks (s : Set Nat.Primes) where
  q₀ : s
  q₁ : s
  distinct : q₀ ≠ q₁

variable (e : Embeddings) {s t : Set Nat.Primes} {p : Nat.Primes}

abbrev loc (s : Set Nat.Primes) (q : Nat.Primes) : GQp q →* GKS (supQ s) :=
  Detection.loc e s q

abbrev sites (M : Marks s) : Sites (GKS (supQ s)) s where
  D v := GQp v.val
  grp _ := inferInstance
  loc v := loc e s v.val
  fr v := North.frob v.val
  inertia v := North.inertia v.val
  q₀ := M.q₀
  q₁ := M.q₁
  distinct := M.distinct

theorem continuous_loc (s : Set Nat.Primes) (q : Nat.Primes) : Continuous (loc e s q) :=
  Detection.loc_continuous e s q

abbrev character {s : Set Nat.Primes} (hp : p ∈ s) : GKS (supQ s) →* ZMod p :=
  quotientTate (supQ s) p (Detection.away hp)

theorem globalConditions (hp : p ∈ s) : Conditions (character hp) (𝓝) :=
  quotientConditions (supQ s) (Detection.away hp)

theorem localConditions (hp : p ∈ s) (v : s) :
    Conditions ((character hp).comp (loc e s v.val)) (𝓝) :=
  ⟨mul_nhds,fun _ => (continuous_loc e s v.val).continuousAt ((globalConditions hp).lc _)⟩

theorem agree (hp : p ∈ s) (q : Nat.Primes) (g : GQp q) :
    character hp (loc e s q g) = ((Curve.atPrime p q).w g).val := by
  let a : localGal Bottom (e q) := ⟨g,by rw [localGal_bot]; trivial⟩
  have h := LocalCyclic.line_apply Bottom p (e q) a 1
  change ((Curve.atPrime p q).w g).val * 1 = character hp (loc e s q g) * 1 at h
  simpa only [mul_one] using h.symm

theorem scalar (hp : p ∈ s) (q : Nat.Primes) :
    (character hp).comp (loc e s q) = Curve.localScalar p q :=
  MonoidHom.ext fun g => (agree e hp q g).trans (Curve.scalar_at p q g).symm

theorem degree_at (p q : Nat.Primes) :
    (Curve.atPrime p q).deg = if p = q then 1 else 0 := by
  rw [ECPoints.Local.FieldBase.deg]
  change (if p.val = q.val then (MonoidHom.id (GQp q)).range.index else 0) = _
  have htop : (MonoidHom.id (GQp q)).range = ⊤ := MonoidHom.range_eq_top.mpr surjective_id
  rw [htop,Subgroup.index_top]
  by_cases h : p = q
  · rw [ite_eq_left h,ite_eq_left (congrArg Subtype.val h)]
  · rw [ite_eq_right h,ite_eq_right (fun a => h (Subtype.ext a))]

theorem degree_sum [Fintype s] (hp : p ∈ s) :
    ∑ v : s, (Curve.atPrime p v.val).deg = 1 := by
  classical
  rw [Finset.sum_eq_single (⟨p,hp⟩ : s),degree_at,ite_eq_left rfl]
  · intro v _ hn
    rw [degree_at,ite_eq_right]
    exact fun h => hn (Subtype.ext h.symm)
  · simp

end ECPoints.Global.Prime

#print axioms ECPoints.Global.Prime.scalar
#print axioms ECPoints.Global.Prime.degree_sum
