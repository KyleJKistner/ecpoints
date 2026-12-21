import Bridge.GlobalPerfect
import Bridge.CompactSplit

/-!
# Prescribing H² classes on a retract with no invariants

Pass from the balanced representation to a summand by pushing
ordinary classes forward and retracting them. The known equations
for the full representation vanish identically on this summand.
No assertion about the Euler characteristic, compact pairing or
fixed points of a complementary representation is required.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

namespace ECPoints.Global.Split
open OAI.NumberTheory.Transcendence Arith Modularity.Def Modularity.Def.LocalEP
open Selmer Primitive Boundary ResidualRows ContinuousFibre ContinuousTail
  ScalarRealization ArithDual ContinuousTail.Extension
open Function Module Representation
open scoped Topology

variable {Γ V W S : Type} [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup V] [AddCommGroup W]
  {A : Sites Γ S} [∀ v, TopologicalSpace (A.D v)]
local infix:25 " ⟶ " => IntertwiningMap

section Second
variable {k : Type} [Field k] [Module k V] [Module k W]
  {μ : Representation k Γ V} {ν : Representation k Γ W}
  (m : MulCont (𝓝 : Γ → Filter Γ)) (a : LC₁ (𝓝) μ) (b : LC₁ (𝓝) ν)

def two (i : μ ⟶ ν) :
    Local.Tail.second m a →ₗ[k] Local.Tail.second m b :=
  (Local.Tail.comparison m b).symm.toLinearMap.comp
    ((hm i).comp (Local.Tail.comparison m a).toLinearMap)

theorem two_apply (i : μ ⟶ ν) (x : Local.Tail.second m a) :
    Local.Tail.comparison m b (two m a b i x) = hm i (Local.Tail.comparison m a x) :=
  (Local.Tail.comparison m b).apply_symm_apply _

theorem two_cls (i : μ ⟶ ν) (x : LinearMap.ker (Local.Tail.diff m a 2)) :
    two m a b i (cls (Local.Tail.diff m a 1) (Local.Tail.diff m a 2) x) =
    cls (Local.Tail.diff m b 1) (Local.Tail.diff m b 2) (Tables.postCycles m a b i 2 x) := by
  apply (Local.Tail.comparison m b).injective
  rw [two_apply,Local.Tail.comparison_cls,Local.Tail.comparison_cls,
    Tables.postCycles_two,hm_cls]

theorem two_split (i : μ ⟶ ν) (r : ν ⟶ μ) (ri : ∀ x, r (i x) = x)
    (x : Local.Tail.second m a) : two m b a r (two m a b i x) = x := by
  apply (Local.Tail.comparison m a).injective
  have e : r.comp i = IntertwiningMap.id μ :=
    IntertwiningMap.ext (LinearMap.ext ri)
  rw [two_apply,two_apply,← hm_comp,e,hm_id]

variable (G : Diagram A μ (𝓝) (fun _ => 𝓝)) (J : Diagram A ν (𝓝) (fun _ => 𝓝))

def atSite (i : μ ⟶ ν) (v : S) :
    IntertwiningMap (μ.comp (A.loc v)) (ν.comp (A.loc v)) :=
  ⟨i.toLinearMap,fun g => i.isIntertwining' (A.loc v g)⟩

def locals (i : μ ⟶ ν) (x : ∀ v, LocalH2 G v) : ∀ v, LocalH2 J v :=
  fun v => two (G.local_mul v) (G.action v) (J.action v) (atSite i v) (x v)

theorem locals_split (i : μ ⟶ ν) (r : ν ⟶ μ) (ri : ∀ x, r (i x) = x)
    (x : ∀ v, LocalH2 G v) : locals J G r (locals G J i x) = x :=
  funext fun v => two_split (G.local_mul v) (G.action v) (J.action v)
    (atSite i v) (atSite r v) ri (x v)

theorem natural (i : μ ⟶ ν) (x : H2 G) :
    restrictionH2 J (two G.mul G.act J.act i x) = locals G J i (restrictionH2 G x) := by
  obtain ⟨z,rfl⟩ := cls_surjective (globalD G 1) (globalD G 2) x
  funext v
  let y : LinearMap.ker (localD G v 2) := ⟨Extension.res G v 2 z.val,by
    rw [LinearMap.mem_ker,← res_comm,LinearMap.mem_ker.mp z.property,map_zero]⟩
  change restrictionH2 J (two G.mul G.act J.act i (cls _ _ z)) v =
    two (G.local_mul v) (G.action v) (J.action v) (atSite i v) (cls _ _ y)
  rw [two_cls,two_cls]
  rfl

theorem onto (i : μ ⟶ ν) (r : ν ⟶ μ) (ri : ∀ x, r (i x) = x)
    (enough : ∀ x, locals G J i x ∈ LinearMap.range (restrictionH2 J)) :
    Surjective (restrictionH2 G) := by
  intro x
  obtain ⟨y,hy⟩ := enough x
  exact ⟨two J.mul J.act G.act r y,by rw [natural,hy,locals_split G J i r ri]⟩

end Second


attribute [local instance] factInterp
variable {p : Nat.Primes} [Module (ZMod p) V] [Module (ZMod p) W]
  {μ : Representation (ZMod p) Γ V} {ν : Representation (ZMod p) Γ W}
  {χ : Γ →* ZMod p}
  (G : Diagram A μ (𝓝) (fun _ => 𝓝)) (J : Diagram A ν (𝓝) (fun _ => 𝓝))
  (K : ∀ v, Conditions (χ.comp (A.loc v)) (𝓝))
  (I : ∀ v, (K v).H2 →ₗ[ZMod p] ZMod p)
  (b : ∀ v, LocalCup.TateTarget p (A.D v))
  (agree : ∀ v g, χ (A.loc v g) = ((b v).w g).val)
  (B : W ≃ₗ[ZMod p] Module.Dual (ZMod p) W)
  (sim : ∀ g x y, B (ν g x) (ν g y) = χ g * B x y)
local notation "k" => ZMod p

theorem site_kill (i : μ ⟶ ν) (v : S) (x : LocalH2 G v) (t : Obstruction.Fixed ν)
    (zero : ∀ y, B t.val (i y) = 0) :
    Obstruction.localTest J K I b agree (Obstruction.fixed B)
      (Obstruction.fixed_equiv B sim) v t
      (two (G.local_mul v) (G.action v) (J.action v) (atSite i v) x) = 0 := by
  let f := Obstruction.localHom b agree (Obstruction.fixed B)
    (Obstruction.fixed_equiv B sim) v t
  have e : f.comp (atSite i v) = 0 := IntertwiningMap.ext (LinearMap.ext zero)
  let c := LocalCup.comparison (b v) (K v) (agree v)
  change I v (c.symm (hm f (Local.Tail.comparison (J.local_mul v) (J.action v)
    (two (G.local_mul v) (G.action v) (J.action v) (atSite i v) x)))) = 0
  rw [two_apply,← hm_comp,e,map_zero,LinearMap.zero_apply,map_zero,map_zero]

variable [Fintype S]

theorem onto_of_equations (i : μ ⟶ ν) (r : ν ⟶ μ) (ri : ∀ x, r (i x) = x)
    (zero : ∀ t : Obstruction.Fixed ν, ∀ y, B t.val (i y) = 0)
    (image : ∀ a, a ∈ LinearMap.range (restrictionH2 J) ↔
      ∀ t, Obstruction.test J K I b agree (Obstruction.fixed B)
        (Obstruction.fixed_equiv B sim) t a = 0) :
    Surjective (restrictionH2 G) := by
  refine onto G J i r ri fun x => (image _).mpr fun t => ?_
  change ∑ v, Obstruction.localTest J K I b agree (Obstruction.fixed B)
    (Obstruction.fixed_equiv B sim) v t (locals G J i x v) = 0
  exact Finset.sum_eq_zero fun v _ => site_kill G J K I b agree B sim i v (x v) t (zero t)

variable [StarRing (ZMod p)]
  {f : Translation.Form (ZMod p) V} {F : Translation.Form (ZMod p) W}

omit [TopologicalSpace Γ] in
theorem orthogonal (i : μ ⟶ ν) (a : ν ⟶ μ)
    (ia : ∀ x y, F.pair (i x) y = f.pair x (a y))
    (pair : ∀ x y, B x y = F.pair x y)
    (silent : ∀ x, (∀ g, μ g x = x) → x = 0)
    (t : Obstruction.Fixed ν) (y : V) : B t.val (i y) = 0 := by
  have ha : a t.val = 0 := silent _ fun g => by
    rw [← a.isIntertwining,t.property]
  rw [pair,F.skew,ia,ha,f.zero_right,star_zero,neg_zero]

end ECPoints.Global.Split

#print axioms ECPoints.Global.Split.onto_of_equations
#print axioms ECPoints.Global.Split.orthogonal
