import Bridge.BarShift
import Bridge.EulerTail
import Selmer.ArithDualCD

/-!
# Cohomological dimension by finite lifting

Right exactness of OAI's H² on the finite continuous representations
implies the full archived CD assertion. A degree-two class lift is
corrected to an exact cochain lift. In every subsequent degree the
insertion into a finite permutation module and quotient correction
supply the induction.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

namespace ECPoints.Global

open Filter Function Representation
open Selmer Primitive ContinuousTail ContinuousFibre
open OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP
open OAI.NumberTheory.Transcendence.Arith.LocalCoh (Z2 H cls cls_surjective)
open scoped Topology

variable {G k L M N : Type} [Group G] [TopologicalSpace G] [Field k]
  [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
  [Module k L] [Module k M] [Module k N]
  {ℓ : Representation k G L} {μ : Representation k G M} {ν : Representation k G N}
local infix:25 " ⟶ " => IntertwiningMap

/-- This is exactly the conclusion of the low-degree OAI exactness argument. -/
def RightExact (k G : Type) [Field k] [Group G] [TopologicalSpace G] : Prop :=
  ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Finite M] [Finite N] {μ : Representation k G M} {ν : Representation k G N}
    (f : μ ⟶ ν), IsLocallyConstant μ → Surjective f → Surjective (hm f)

namespace Tables

def push (f : μ ⟶ ν) (n : ℕ) : Co k M (𝓝 : G → Filter G) n →ₗ[k] Co k N (𝓝 : G → Filter G) n where
  toFun z := ⟨f ∘ z.val,fun t => (z.property t).mono fun _ h => congrArg f h⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add f _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul f _ _)

lemma push_injective (f : μ ⟶ ν) (hi : Injective f) (n : ℕ) :
    Injective (push f n) := by
  intro x y e
  exact Subtype.ext (funext fun t => hi (congrFun (congrArg Subtype.val e) t))

lemma push_surjective (f : μ ⟶ ν) (hs : Surjective f) (n : ℕ) :
    Surjective (push f n) := by
  choose s h using hs
  intro y
  refine ⟨⟨s ∘ y.val,fun t => (y.property t).mono fun _ e => congrArg s e⟩,?_⟩
  exact Subtype.ext (funext fun t => h (y.val t))

lemma push_exact (i : ℓ ⟶ μ) (f : μ ⟶ ν) (s : SES i f) (n : ℕ) :
    Exact (push i n) (push f n) := by
  intro y
  constructor
  · intro e
    choose x hx using fun t => (s.exact (y.val t)).mp
      (show f (y.val t) = 0 from congrFun (congrArg Subtype.val e) t)
    have lx : LC₁ (argFilter (𝓝) n) x := by
      intro t
      apply (y.property t).mono
      intro u eq
      exact s.inj ((hx u).trans (eq.trans (hx t).symm))
    exact ⟨⟨x,lx⟩,Subtype.ext (funext hx)⟩
  · rintro ⟨x,rfl⟩
    exact Subtype.ext (funext fun _ => s.comp _)

variable (m : MulCont (𝓝 : G → Filter G))
  (a : LC₁ (𝓝) μ) (b : LC₁ (𝓝) ν)

lemma push_d (f : μ ⟶ ν) (n : ℕ) (x : Co k M (𝓝 : G → Filter G) n) :
    push f (n+1) (d μ m a n x) = d ν m b n (push f n x) :=
  Subtype.ext (bar_post f n x.val).symm

def postCycles (f : μ ⟶ ν) (n : ℕ) :
    LinearMap.ker (d μ m a n) →ₗ[k] LinearMap.ker (d ν m b n) :=
  (push f n).restrict fun x hx => by
    rw [LinearMap.mem_ker,← push_d m a b,LinearMap.mem_ker.mp hx,map_zero]

lemma postCycles_two (f : μ ⟶ ν) (z : LinearMap.ker (d μ m a 2)) :
    ECPoints.Local.Tail.cycles m b (postCycles m a b f 2 z) =
      z2m f (ECPoints.Local.Tail.cycles m a z) := rfl

/-- Every degree n cycle lifts to a cycle, with equality as tables. -/
def Lifts (k : Type) [Field k] (m : MulCont (𝓝 : G → Filter G)) (n : ℕ) : Prop :=
  ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Finite M] [Finite N] {μ : Representation k G M} {ν : Representation k G N}
    (f : μ ⟶ ν) (a : LC₁ (𝓝) μ) (b : LC₁ (𝓝) ν), Surjective f →
    ∀ z : Co k N (𝓝 : G → Filter G) n, d ν m b n z = 0 →
      ∃ x, d μ m a n x = 0 ∧ push f n x = z

/-- Correct a lift in H² by the differential of a lifted one-cochain.
The comparison with OAI is used on actual representatives. -/
theorem lifts_two (sur : RightExact k G) : Lifts k m 2 := by
  intro M N _ _ _ _ _ _ μ ν f a b hf z hz
  let w : LinearMap.ker (d ν m b 2) := ⟨z,hz⟩
  have hc : IsLocallyConstant μ := (IsLocallyConstant.iff_eventually_eq _).mpr a
  obtain ⟨q,hq⟩ := sur f hc hf (cls ν (ECPoints.Local.Tail.cycles m b w))
  obtain ⟨v,rfl⟩ := cls_surjective q
  obtain ⟨u,rfl⟩ := (ECPoints.Local.Tail.cycles m a).surjective v
  have e : cls ν (ECPoints.Local.Tail.cycles m b (w - postCycles m a b f 2 u)) = 0 := by
    change cls ν (ECPoints.Local.Tail.cycles m b w -
      ECPoints.Local.Tail.cycles m b (postCycles m a b f 2 u)) = 0
    rw [map_sub,postCycles_two,← hm_cls,hq,sub_self]
  obtain ⟨c,hc⟩ := (ArithDual.cls_zero _ _ _).mp ((ECPoints.Local.Tail.kills m b _).mpr e)
  obtain ⟨y,rfl⟩ := push_surjective f hf 1 c
  refine ⟨u.val + d μ m a 1 y,?_,?_⟩
  · rw [map_add,LinearMap.mem_ker.mp u.property,d_d,add_zero]
  · change d ν m b 1 (push f 1 y) = z - push f 2 u.val at hc
    rw [map_add,push_d m a b,hc,add_sub_cancel]


variable [IsTopologicalGroup G] [CompactSpace G]

/-- Kill the cocycle, lift the projected primitive to a closed table,
then subtract it. This is the sole inductive step in the vanishing. -/
theorem discharge [Finite M] (n : ℕ) (hl : Lifts k m n)
    (z : Co k M (𝓝 : G → Filter G) (n+1)) (hz : d μ m a (n+1) z = 0) :
    ∃ y, d μ m a n y = z := by
  have lc : IsLocallyConstant μ := (IsLocallyConstant.iff_eventually_eq _).mpr a
  obtain ⟨U,t,ht⟩ := efface lc n z (congrArg Subtype.val hz)
  let X := G ⧸ U.toSubgroup
  have : Finite X := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  let o := coset U.toSubgroup U.isOpen
  let i := diag μ X
  let f := cokOut i
  have l := o.lc_permute lc
  have s : SES i f := cok_seq l o.inj_diag
  have h := (IsLocallyConstant.iff_eventually_eq _).mp l
  have j := (IsLocallyConstant.iff_eventually_eq _).mp s.right
  have dt : d (permute μ X) m h n t = push i (n+1) z := Subtype.ext ht
  have eq : d (cokR i) m j n (push f n t) = 0 := by
    rw [← push_d m h j,dt]
    exact (push_exact i f s _ _).mpr ⟨z,rfl⟩
  have := Finite.of_surjective f s.surj
  obtain ⟨w,hw,e⟩ := hl f h j s.surj _ eq
  obtain ⟨y,hy⟩ := (push_exact i f s n (t-w)).mp (by rw [map_sub,e,sub_self])
  refine ⟨y,push_injective i s.inj _ ?_⟩
  rw [push_d m a h,hy,map_sub,dt,hw,sub_zero]

theorem lift_next (n : ℕ) (hl : Lifts k m n) : Lifts k m (n+1) := by
  intro M N _ _ _ _ _ _ μ ν f a b hf z hz
  obtain ⟨y,rfl⟩ := discharge m b n hl z hz
  obtain ⟨x,rfl⟩ := push_surjective f hf n y
  exact ⟨d μ m a n x,d_d μ m a n x,push_d m a b f n x⟩

theorem lift_all (sur : RightExact k G) (n : ℕ) : Lifts k m (n+2) := by
  induction n with
  | zero => exact lifts_two m sur
  | succ n ih => exact lift_next m (n+2) ih

end Tables

variable [IsTopologicalGroup G] [CompactSpace G]

/-- All higher continuous degrees vanish in the archive's exact convention. -/
theorem cd_of_rightExact (sur : RightExact k G) :
    Selmer.ArithDual.CD k (𝓝 : G → Filter G) := by
  intro W _ _ _ ρ m lc n
  apply ArithDual.subsingleton_of_exact
  exact Tables.discharge m lc _ (Tables.lift_all m sur n)

end ECPoints.Global

#print axioms ECPoints.Global.cd_of_rightExact
