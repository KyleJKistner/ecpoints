import Bridge.ConnectingExact
import Bridge.RestrictionSplit

/-!
# Exactness for coefficients on the archived compact complex

An equivariant short exact sequence of discrete representations
gives exactness at the middle compact H² without a chosen equivariant
section. The connecting maps out of local H¹ commute with both arrows.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8000

namespace ECPoints.Global.Row
open Selmer Primitive Boundary Bar ResidualRows ContinuousFibre ContinuousTail ArithDual
open ContinuousTail.Extension ECPoints.Global.Tables
open OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP (SES)
open Function Module Representation
open scoped Topology

variable {k Γ S U V W : Type} [Field k] [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  {ρ : Representation k Γ U} {μ : Representation k Γ V} {ν : Representation k Γ W}
  {A : Sites Γ S} [∀ v, TopologicalSpace (A.D v)]
  (D : Diagram A ρ (𝓝) (fun _ => 𝓝)) (G : Diagram A μ (𝓝) (fun _ => 𝓝))
  (J : Diagram A ν (𝓝) (fun _ => 𝓝))
local infix:25 " ⟶ " => IntertwiningMap

def chain (f : μ ⟶ ν) (n : ℕ) : CompactCo G n →ₗ[k] CompactCo J n :=
  (push f (n+1)).prodMap (LinearMap.pi fun v =>
    (push (Split.atSite (A := A) f v) n).comp (LinearMap.proj v))

theorem chain_comm (f : μ ⟶ ν) (n : ℕ) (x : CompactCo G n) :
    chain G J f (n+1) (compactD G n x) = compactD J n (chain G J f n x) := by
  refine Prod.ext (push_d G.mul G.act J.act f (n+1) x.1) ?_
  funext v
  let g := Split.atSite (A := A) f v
  change push g (n+1) (Extension.res G v (n+1) x.1 - localD G v n (x.2 v)) =
    Extension.res J v (n+1) (push f (n+1) x.1) - localD J v n (push g n (x.2 v))
  rw [map_sub,push_d (G.local_mul v) (G.action v) (J.action v)]
  rfl

theorem chain_injective (f : μ ⟶ ν) (h : Injective f) (n : ℕ) :
    Injective (chain G J f n) := by
  intro x y e
  refine Prod.ext (push_injective f h _ (congrArg Prod.fst e)) ?_
  exact funext fun v => push_injective (Split.atSite (A := A) f v) h n
    (congrFun (congrArg Prod.snd e) v)

theorem chain_surjective (f : μ ⟶ ν) (h : Surjective f) (n : ℕ) :
    Surjective (chain G J f n) := by
  intro y
  obtain ⟨z,hz⟩ := push_surjective f h _ y.1
  choose t ht using fun v => push_surjective (Split.atSite (A := A) f v) h n (y.2 v)
  exact ⟨(z,t),Prod.ext hz (funext ht)⟩

theorem chain_exact (i : ρ ⟶ μ) (f : μ ⟶ ν) (s : SES i f) (n : ℕ) :
    Exact (chain D G i n) (chain G J f n) := by
  have sv (v : S) : SES (Split.atSite (A := A) i v) (Split.atSite (A := A) f v) :=
    ⟨s.inj,s.exact,s.surj,(IsLocallyConstant.iff_eventually_eq _).mpr (G.action v)⟩
  intro y
  constructor
  · intro e
    obtain ⟨z,hz⟩ := (push_exact i f s (n+1) y.1).mp (congrArg Prod.fst e)
    choose t ht using fun v => (push_exact _ _ (sv v) n (y.2 v)).mp
      (congrFun (congrArg Prod.snd e) v)
    exact ⟨(z,t),Prod.ext hz (funext ht)⟩
  · rintro ⟨x,rfl⟩
    exact Prod.ext ((push_exact i f s (n+1) _).mpr ⟨x.1,rfl⟩)
      (funext fun v => (push_exact _ _ (sv v) n _).mpr ⟨x.2 v,rfl⟩)

def cocycles (f : μ ⟶ ν) : CompactZ2 G →ₗ[k] CompactZ2 J :=
  (chain G J f 1).restrict fun x hx => by
    rw [LinearMap.mem_ker,← chain_comm,LinearMap.mem_ker.mp hx,map_zero]

def compact (f : μ ⟶ ν) : CompactH2 G →ₗ[k] CompactH2 J :=
  fromOrdinary (compactD G 0) (compactD G 1) ((compactClass J).comp (cocycles G J f))
    (fun _ y e => (cls_zero _ _ _).mpr ⟨chain G J f 0 y,
      (chain_comm G J f 0 y).symm.trans (congrArg (chain G J f 1) e)⟩)

theorem compact_apply (f : μ ⟶ ν) (z : CompactZ2 G) :
    compact G J f (compactClass G z) = compactClass J (cocycles G J f z) := rfl

theorem compact_exact (i : ρ ⟶ μ) (f : μ ⟶ ν) (s : SES i f) :
    Exact (compact D G i) (compact G J f) := by
  intro z
  constructor
  · obtain ⟨c,rfl⟩ := cls_surjective _ _ z
    intro h
    obtain ⟨y,hy⟩ := (cls_zero _ _ (cocycles G J f c)).mp h
    obtain ⟨w,rfl⟩ := chain_surjective G J f s.surj 0 y
    let d : CompactZ2 G := ⟨compactD G 0 w,LinearMap.congr_fun (compactD_comp G 0) w⟩
    have e : chain G J f 1 (c-d).val = 0 := by
      change chain G J f 1 (c.val - compactD G 0 w) = 0
      rw [map_sub,chain_comm,hy]
      exact sub_self _
    obtain ⟨t,ht⟩ := (chain_exact D G J i f s 1 _).mp e
    have hclosed : compactD D 1 t = 0 := by
      apply chain_injective D G i s.inj 2
      rw [chain_comm,ht,LinearMap.mem_ker.mp (c-d).property,map_zero]
    let b : CompactZ2 D := ⟨t,hclosed⟩
    have h₁ : cocycles D G i b = c-d := Subtype.ext ht
    have h₂ : compactClass G d = 0 := (cls_zero _ _ d).mpr ⟨w,rfl⟩
    refine ⟨compactClass D b,?_⟩
    rw [compact_apply,h₁]
    exact (map_sub (compactClass G) c d).trans (by rw [h₂,sub_zero])
  · rintro ⟨x,rfl⟩
    obtain ⟨c,rfl⟩ := cls_surjective _ _ x
    have h : cocycles G J f (cocycles D G i c) = 0 :=
      Subtype.ext ((chain_exact D G J i f s 1 _).mpr ⟨c.val,rfl⟩)
    change compactClass J (cocycles G J f (cocycles D G i c)) = 0
    rw [h,map_zero]


def localOnZ (A : Sites Γ S) [∀ v, TopologicalSpace (A.D v)] (f : μ ⟶ ν) :
    localCycles A μ (fun _ => 𝓝) →ₗ[k] localCycles A ν (fun _ => 𝓝) where
  toFun x := ⟨fun v => f ∘ x.val v,by
    refine ⟨fun v g => (x.property.1 v g).mono fun _ e => congrArg f e,?_⟩
    funext v g h
    let y : placeCycles (μ.comp (A.loc v)) (𝓝) :=
      ⟨x.val v,x.property.1 v,congrFun x.property.2 v⟩
    exact congrFun (congrFun (Split.onOne (𝓝) (Split.atSite (A := A) f v) y).property.2 g) h⟩
  map_add' x y := Subtype.ext (funext fun v => funext fun g => map_add f (x.val v g) (y.val v g))
  map_smul' r x := Subtype.ext (funext fun v => funext fun g => map_smul f r (x.val v g))

def onLocal (A : Sites Γ S) [∀ v, TopologicalSpace (A.D v)] (f : μ ⟶ ν) :
    LocalH1 A μ (fun _ => 𝓝) →ₗ[k] LocalH1 A ν (fun _ => 𝓝) :=
  (localBoundaries A μ (fun _ => 𝓝)).mapQ _ (localOnZ A f) (by
    rintro x ⟨v,e⟩
    refine ⟨f ∘ v,?_⟩
    change (fun t => f ∘ x.val t) = _
    rw [e]
    funext t g
    simp only [bd,d0,MonoidHom.comp_apply,comp_apply,map_sub,f.isIntertwining])

omit [TopologicalSpace Γ] in
theorem onLocal_apply (f : μ ⟶ ν) (x : localCycles A μ (fun _ => 𝓝)) :
    onLocal A f (localClass A μ (fun _ => 𝓝) x) =
      localClass A ν (fun _ => 𝓝) (localOnZ A f x) := rfl

theorem onLocal_zero (i : ρ ⟶ μ) (f : μ ⟶ ν) (s : SES i f)
    (x : LocalH1 A ρ (fun _ => 𝓝)) : onLocal A f (onLocal A i x) = 0 := by
  obtain ⟨a,rfl⟩ := (localBoundaries A ρ (fun _ => 𝓝)).mkQ_surjective x
  have e : localOnZ A f (localOnZ A i a) = 0 :=
    Subtype.ext (funext fun v => funext fun g => s.comp (a.val v g))
  change localClass A ν (fun _ => 𝓝) (localOnZ A f (localOnZ A i a)) = 0
  rw [e,map_zero]

theorem connects (f : μ ⟶ ν) (x : LocalH1 A μ (fun _ => 𝓝)) :
    compact G J f (connecting G x) = connecting J (onLocal A f x) := by
  obtain ⟨a,rfl⟩ := (localBoundaries A μ (fun _ => 𝓝)).mkQ_surjective x
  change compactClass J (cocycles G J f (liftLocal G a)) =
    compactClass J (liftLocal J (localOnZ A f a))
  apply congrArg (compactClass J)
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  exact map_zero (push f 2)

variable [StarRing k] [TrivialStar k]
  {f : Translation.Form k V} {F : Translation.Form k W} {χ : Γ →* k}
  (s : ∀ g x y, f.pair (μ g x) (μ g y) = χ g * f.pair x y)
  (t : ∀ g x y, F.pair (ν g x) (ν g y) = χ g * F.pair x y)

theorem cup (i : μ ⟶ ν) (a : ν ⟶ μ)
    (adj : ∀ x y, F.pair (i x) y = f.pair x (a y))
    (z : CompactH2 G) (x : PlaceH1 ν (𝓝)) :
    compactCup J t (compact G J i z) x = compactCup G s z (Split.one (𝓝) a x) := by
  obtain ⟨c,rfl⟩ := cls_surjective _ _ z
  exact Split.cup_adj G J s t i a adj c x

end ECPoints.Global.Row
#print axioms ECPoints.Global.Row.compact_exact
#print axioms ECPoints.Global.Row.connects
#print axioms ECPoints.Global.Row.cup
