import Bridge.PrimeMarkedInvariant

/-!
# Residue fields and the finite decomposition action

Use the reduction in North at the chosen embedding of the finite
recording field. Arithmetic Frobenius, inertia and generation all
come from the absolute local group.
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

variable {q : Nat.Primes}

/-- Local integral elements of the recording field. -/
def ring (ι : F →+* Qpbar q) : Subring F where
  carrier := {x | ‖ι x‖ ≤ 1}
  zero_mem' := by change ‖ι 0‖ ≤ 1; rw [map_zero,norm_zero]; exact zero_le_one
  one_mem' := by change ‖ι 1‖ ≤ 1; rw [map_one,norm_one]
  neg_mem' := by
    intro x hx
    change ‖ι (-x)‖ ≤ 1
    rw [map_neg,norm_neg]
    exact hx
  add_mem' := by
    intro x y hx hy
    change ‖ι (x+y)‖ ≤ 1
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  mul_mem' := by
    intro x y hx hy
    change ‖ι (x*y)‖ ≤ 1
    rw [map_mul,norm_mul]
    exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans ((one_mul _).trans_le hy)

lemma mem_ring (ι : F →+* Qpbar q) (x : F) : x ∈ ring (q := q) ι ↔ ‖ι x‖ ≤ 1 := Iff.rfl

def red (ι : F →+* Qpbar q) : ring (q := q) ι →+* North.kL q where
  toFun x := North.small q (ι x.val)
  map_zero' := by change North.small q (ι 0) = _; rw [map_zero]; exact North.small_zero q
  map_one' := by change North.small q (ι 1) = _; rw [map_one]; exact North.small_one q
  map_add' x y := by
    change North.small q (ι (x.val+y.val)) = _
    rw [map_add]
    exact North.small_add q x.property y.property
  map_mul' x y := by
    change North.small q (ι (x.val*y.val)) = _
    rw [map_mul]
    exact North.small_mul q x.property y.property

def chart (D : Roots (ZMod p) F) (dp : D.p = p.val) (ι : F →+* Qpbar q)
    (split : p.val ∣ q.val - 1) : KummerAction.Reduction D (North.kL q) where
  B := ring (q := q) ι
  red := red (q := q) ι
  prime_to := by
    rw [dp]
    exact mt (CharP.cast_eq_zero_iff _ q.val p.val).mp (Mark.away split)
  integral x n hn h := by
    change ‖ι (x^n)‖ ≤ 1 at h
    change ‖ι x‖ ≤ 1
    rw [map_pow,norm_pow] at h
    exact le_of_not_gt (fun he => h.not_gt (one_lt_pow₀ he hn.ne'))

variable (e : Embeddings) (M : Marks s) (lπ : LC₁ (𝓝) π)

local notation "A" => quotientSites e M π

include lπ in
lemma generates (v : s) (g : (A).D v) :
    ∃ (n : ℕ) (a : (A).D v), a ∈ (A).inertia v ∧ g = (A).fr v ^ n * a := by
  obtain ⟨x,rfl⟩ := MonoidHom.rangeRestrict_surjective (π.comp (loc e s v.val)) g
  obtain ⟨n,i,hi,h⟩ := Curve.north_generates v.val x _ (decomposition_lc e π lπ v x)
  have eq : decompositionMap e π v (North.frob v.val ^ n * i) = decompositionMap e π v x := h
  refine ⟨n,decompositionMap e π v i,Subgroup.mem_map.mpr ⟨i,hi,rfl⟩,?_⟩
  erw [map_mul,map_pow] at eq
  exact eq.symm

namespace Realization
variable (B : Realization π D L)

def site (v : s) (split : p.val ∣ v.val.val - 1) : KummerAction.Site D L (A) v v.val.val where
  K := North.kL v.val
  J := chart D B.dp (B.embedding e v) split
  char n := CharP.cast_eq_zero_iff _ _ n
  e := Mark.degree p v.val
  size := by
    rw [B.dp,mul_comm,Mark.size split,add_comm,Nat.sub_add_cancel v.val.property.pos]
  inertia u hu x y h := by
    obtain ⟨g,hg,rfl⟩ := Subgroup.mem_map.mp hu
    have eq : B.embedding e v y.val = g (B.embedding e v x.val) :=
      (congrArg (B.embedding e v) h.symm).trans (B.local_action e v g _)
    exact (congrArg (North.small v.val) eq).trans (North.small_inertia _ hg _)
  frobenius x y h := by
    have eq : B.embedding e v y.val = North.frob v.val (B.embedding e v x.val) :=
      (congrArg (B.embedding e v) h.symm).trans (B.local_action e v (North.frob v.val) _)
    exact (congrArg (North.small v.val) eq).trans (North.small_frob _ _)
  gen := generates e M lπ v

include B in
theorem stable (v : s) (g : (A).D v) (x : F) (hx : ‖B.embedding e v x‖ ≤ 1) :
    ‖B.embedding e v (L ((A).loc v g) x)‖ ≤ 1 := by
  obtain ⟨a,rfl⟩ := MonoidHom.rangeRestrict_surjective (π.comp (loc e s v.val)) g
  exact (congrArg norm (B.local_action e v a x)).trans_le ((North.norm_gloc a _).trans_le hx)

end Realization
end ECPoints.Global.Prime.Excision.Marked

#print axioms ECPoints.Global.Prime.Excision.Marked.Realization.site
#print axioms ECPoints.Global.Prime.Excision.Marked.Realization.stable
