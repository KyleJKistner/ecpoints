import Bridge.PrimeMarkedCoordinates
import Bridge.PrimeMarkedInflate
import Selmer.MarkedMatching

/-!
# Marked invariants for rational finite records

The only input about the field action is equivariance in the algebraic
closure. The Tate character, both ring actions, both scalar evaluations
and the carry law then agree on the nose.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.Marked
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp
variable {s t : Set Nat.Primes} {p : Nat.Primes}


open ECPoints.Global.NorthBridge Selmer.KummerAction
open Selmer.CochainLift Selmer.ActionSwitch
variable {Γ F : Type} [Field F] [Group Γ]
  {π : GKS (supQ s) →* Γ} {D : Roots (ZMod p) F} {L : Γ →* (F →+* F)}

/-- Equivariance for an actual recording field. -/
structure Realization (π : GKS (supQ s) →* Γ) (D : Roots (ZMod p) F)
    (L : Γ →* (F →+* F)) where
  j : F →+* qbar
  dp : D.p = p.val
  hu : j D.u = tateChar p (-1)
  act : ∀ (g : GQ) (x : F), j (L (π (Detection.pi s g)) x) = g (j x)

namespace Realization
variable (B : Realization π D L) (e : Embeddings) (M : Marks s)
  (hp : p ∈ s) (odd : 2 < p.val)

include B in
theorem line : (D.χ L).comp π = character hp := by
  apply MonoidHom.ext
  intro g
  obtain ⟨a,rfl⟩ := Detection.pi_surjective s g
  change D.χ L (π (Detection.pi s a)) = (modCyc p a).val
  apply neg_injective
  apply injective_tateChar p
  have hs (t : ZMod p) : B.j (D.ζ t) = tateChar p (-t) :=
    sign D B.j (RingHom.id qbar) B.hu t
  have em : D.ζ (D.χ L (π (Detection.pi s a))) = L (π (Detection.pi s a)) D.u :=
    D.scalar_spec _ _
  rw [← hs,em,B.act,B.hu,gal_tateChar,mul_neg_one]

include B in
theorem local_act (v : s) (g : GQp v.val) (x : F) :
    B.j (L (π (loc e s v.val g)) x) = resQ (e v.val) g (B.j x) :=
  B.act _ _

abbrev embedding (v : s) : F →+* Qpbar v.val := (e v.val).comp B.j

theorem local_action (v : s) (g : GQp v.val) (x : F) :
    B.embedding e v (L (π (loc e s v.val g)) x) = g (B.embedding e v x) :=
  (congrArg (e v.val) (B.local_act e v g x)).trans (resQ_apply _ _ _)

theorem local_sign (v : s) (a : ZMod p) :
    Brauer.units (B.embedding e v) (MarkedCarry.zeta D a) = Brauer.μ p (e v.val) a := by
  apply Units.ext
  rw [Brauer.mu_val]
  exact sign D (B.embedding e v) (e v.val) (congrArg (e v.val) B.hu) a

variable [Fintype s]

theorem boundary (v : s) (b : GQp v.val → ZMod p) (lc : IsLocallyConstant b) :
    (normalized e M hp odd).inv v (Bar.s1 (Curve.localScalar p v.val) b) = 0 := by
  have h := (normalized e M hp odd).boundary v b ((IsLocallyConstant.iff_eventually_eq _).mp lc)
  exact (congrArg (fun χ => (normalized e M hp odd).inv v (Bar.s1 χ b))
    (Prime.scalar e hp v.val).symm).trans h

variable {A : Sites Γ s} (r : Square (sites e M) A)
  (hr : r.π = π) (v : s)
  (lc : IsLocallyConstant (r.r v))
  (hf : r.r v (North.frob v.val) = A.fr v)
  (hi : ∀ g ∈ North.inertia v.val, r.r v g ∈ A.inertia v)
  (split : p.val ∣ v.val.val - 1)

omit [Fintype s] in
include hr in
theorem square_units (g : GQp v.val) (x : Fˣ) :
    Brauer.units (B.embedding e v) (MarkedCarry.action L A v (r.r v g) x) =
      Brauer.action v.val g (Brauer.units (B.embedding e v) x) := by
  apply Units.ext
  have h : π (loc e s v.val g) = A.loc v (r.r v g) :=
    (congrArg (fun a : GKS (supQ s) →* Γ => a (loc e s v.val g)) hr.symm).trans
      (r.loc v g)
  change B.embedding e v (L (A.loc v (r.r v g)) x.val) = g (B.embedding e v x.val)
  rw [← h]
  exact B.local_action _ _ _ _

omit [Fintype s] in
include B hr in
theorem square_line : (D.χ L).comp r.π = character hp := by
  rw [hr,B.line hp]

def invariant :
    MarkedCarry.Invariant D L A v r
      (Excision.shift e M (normalized e M hp odd) (B.square_line e M hp r hr)) where
  val a := Brauer.ord v.val (Brauer.units (B.embedding e v) a)
  inv := Brauer.finiteValue e (B.embedding e v) (r.r v) ((normalized e M hp odd).inv v)
  classes z _ b := Brauer.finite_classes e (B.embedding e v) (MarkedCarry.action L A v)
    (r.r v) lc _ (boundary e M hp odd v) (B.square_units e M r hr v) z b
  compatible z _ := by
    rw [shift_inv]
    exact Brauer.finite_compatible e (B.embedding e v) (r.r v) _ (boundary e M hp odd v)
      _ (B.local_sign e v) z
  norm a fixed n _ add inert := by
    have h := Brauer.finite_norm e (B.embedding e v) (MarkedCarry.action L A v) (r.r v)
      lc _ (boundary e M hp odd v) odd
      (reverse_negative e M hp odd v (trivial_at split e hp)) (B.square_units e M r hr v)
      split a fixed n (fun g h => (add g h).trans (by rw [B.dp]))
      (fun g hg => inert _ (hi g hg))
    rw [hf] at h
    simp only [B.dp]
    exact h

omit [Fintype s] in
include B v in
private lemma split_of_q {n : ℕ} (h : n * D.p + 1 = v.val.val) :
    p.val ∣ v.val.val - 1 := by
  rw [← h,B.dp,Nat.add_sub_cancel]
  exact dvd_mul_left _ _

omit [Fintype s] in
private lemma uniform {n : ℕ} (h : n = v.val.val) {hn : (n : F) ≠ 0} :
    Brauer.ord v.val (Brauer.units (B.embedding e v) (Units.mk0 (n : F) hn)) = 1 := by
  subst n
  exact Brauer.uniform _

variable (onto : Surjective π) (lπ : LC₁ (𝓝) π)
  {R W ι : Type*} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  [AddCommGroup W] [Module R W] {f : Translation.Form R W} {c : Frobenius.Cochain f Γ ι}
  {old : Finset s}

local notation "X" => sources p e M π onto lπ
local notation "Y" => LocalQuotient.sites (quotientSites e M π) (localSource p e M π lπ)

/-- Both arithmetic invariant packages for the joint recording, including the
extra unramified coordinate. The only mark-specific proofs identify the
natural numbers used in the two field radicals with the two rational primes. -/
def invariants (P : Record D L Y c old)
    (h₀ : P.marks.first.q = M.q₀.val.val) (h₁ : P.marks.second.q = M.q₁.val.val) :
    P.Invariants (X).joint (Excision.shift e M (normalized e M hp odd) (B.line hp)) where
  inv₀ := B.invariant e M hp odd (X).joint rfl M.q₀
    ((IsLocallyConstant.iff_eventually_eq _).mpr ((X).ll M.q₀)) rfl
    (fun g hg => Subgroup.mem_map.mpr ⟨g,hg,rfl⟩) (B.split_of_q M.q₀ h₀)
  inv₁ := B.invariant e M hp odd (X).joint rfl M.q₁
    ((IsLocallyConstant.iff_eventually_eq _).mpr ((X).ll M.q₁)) rfl
    (fun g hg => Subgroup.mem_map.mpr ⟨g,hg,rfl⟩) (B.split_of_q M.q₁ h₁)
  val₀ := B.uniform e M.q₀ h₀
  val₁ := B.uniform e M.q₁ h₁

end Realization
end ECPoints.Global.Prime.Excision.Marked

#print axioms ECPoints.Global.Prime.Excision.Marked.Realization.invariant
#print axioms ECPoints.Global.Prime.Excision.Marked.Realization.invariants
