import MRField.Release.Selmer.ArithDualEuler
import Mathlib.RepresentationTheory.Intertwining

/-!
# The compact adjoint on an orthogonal retract

Everything happens in the Selmer archive's compact cochains before
choosing scalar coordinates. The two pairs of adjoint maps may have
different normalizations. In particular a diagonal whose pairing is
rescaled by the size of a prime-to-p indexing set is allowed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

namespace ECPoints.Global.Split
open Selmer Primitive Boundary Bar ResidualRows ContinuousFibre ContinuousTail ArithDual
open Function Module Representation Filter

variable {k Γ S V W : Type*} [Field k] [Group Γ]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {μ : Representation k Γ V} {ν : Representation k Γ W}
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  (G : Diagram A μ N O) (J : Diagram A ν N O)
local infix:25 " ⟶ " => IntertwiningMap

theorem d1_map (i : μ ⟶ ν) (x : Γ → V) (g h : Γ) :
    d1 ν (i ∘ x) g h = i (d1 μ x g h) := by
  simp only [d1,comp_apply,map_add,map_sub,i.isIntertwining]

def onOne (N : Γ → Filter Γ) (i : μ ⟶ ν) : placeCycles μ N →ₗ[k] placeCycles ν N where
  toFun x := ⟨i ∘ x.val,fun g => (x.property.1 g).mono fun _ h => congrArg i h,by
    funext g h
    rw [d1_map,x.property.2]
    exact map_zero i⟩
  map_add' x y := Subtype.ext (funext fun g => map_add i (x.val g) (y.val g))
  map_smul' r x := Subtype.ext (funext fun g => map_smul i r (x.val g))

def one (N : Γ → Filter Γ) (i : μ ⟶ ν) : PlaceH1 μ N →ₗ[k] PlaceH1 ν N :=
  (placeBoundaries μ N).mapQ _ (onOne N i) (by
    rintro x ⟨v,e⟩
    refine ⟨i v,?_⟩
    change i ∘ x.val = _
    rw [e]
    funext g
    simp only [d0,comp_apply,map_sub,i.isIntertwining])

theorem one_split (i : μ ⟶ ν) (r : ν ⟶ μ) (h : ∀ x, r (i x) = x)
    (x : PlaceH1 μ N) : one N r (one N i x) = x := by
  obtain ⟨a,rfl⟩ := (placeBoundaries μ N).mkQ_surjective x
  exact congrArg (placeBoundaries μ N).mkQ (show onOne N r (onOne N i a) = a from
    Subtype.ext (funext fun g => h (a.val g)))

def onCompact (i : μ ⟶ ν) (z : CompactZ2 G) : CompactZ2 J :=
  compactCycle J (fun g h => i (gl G z.val g h)) (fun v => i ∘ loc G z.val v)
    (by
      intro g h
      obtain ⟨U,hU,V,hV,e⟩ := gl_lc G z.val g h
      exact ⟨U,hU,V,hV,fun x hx y hy => congrArg i (e x hx y hy)⟩)
    (fun v g => (loc_lc G z.val v g).mono fun _ h => congrArg i h)
    (by
      have dc := ((closed_iff G _).mp z.property).1
      funext g h t
      have e := congrArg i (congrFun (congrFun (congrFun dc g) h) t)
      simpa only [d2,map_sub,map_add,i.isIntertwining,Pi.zero_apply,map_zero] using e)
    (by
      intro v
      have dh := ((closed_iff G _).mp z.property).2 v
      funext g h
      have e := congrArg i (congrFun (congrFun dh g) h)
      simpa only [d1,map_sub,map_add,i.isIntertwining,MonoidHom.comp_apply,
        Sites.restrict₂,comp_apply] using e)

theorem split_zero (i : μ ⟶ ν) (r : ν ⟶ μ) (h : ∀ x, r (i x) = x)
    (z : CompactZ2 G) (hz : compactClass J (onCompact G J i z) = 0) :
    compactClass G z = 0 := by
  obtain ⟨a,ha,da,w,dw⟩ := (class_zero J _).mp hz
  apply (class_zero G _).mpr
  refine ⟨r ∘ a,fun g => (ha g).mono fun _ he => congrArg r he,?_,r ∘ w,?_⟩
  · funext g t
    rw [d1_map,da]
    exact h _
  · funext v g
    have e := congrArg r (congrFun (congrFun dw v) g)
    change r (a (A.loc v g) - (ν (A.loc v g) (w v) - w v)) = r (i (loc G z.val v g)) at e
    rw [map_sub,map_sub,r.isIntertwining,h] at e
    exact e


variable [StarRing k] [TrivialStar k]
  {f : Translation.Form k V} {F : Translation.Form k W} {χ : Γ →* k}
  (s : ∀ g x y, f.pair (μ g x) (μ g y) = χ g * f.pair x y)
  (S' : ∀ g x y, F.pair (ν g x) (ν g y) = χ g * F.pair x y)

theorem cup_adj (i : μ ⟶ ν) (a : ν ⟶ μ)
    (adj : ∀ x y, F.pair (i x) y = f.pair x (a y))
    (z : CompactZ2 G) (x : PlaceH1 ν N) :
    compactCup J S' (compactClass J (onCompact G J i z)) x =
    compactCup G s (compactClass G z) (one N a x) := by
  obtain ⟨y,rfl⟩ := (placeBoundaries ν N).mkQ_surjective x
  change compactCup J S' _ _ = compactCup G s _ ((placeBoundaries μ N).mkQ (onOne N a y))
  rw [compactCup_apply,compactCup_apply]
  apply congrArg (scalarClass A χ N O)
  refine Subtype.ext (Prod.ext ?_ ?_)
  · funext g h t
    change F.pair (i (gl G z.val g h)) (ν (g*h) (y.val t)) =
      f.pair (gl G z.val g h) (μ (g*h) (a (y.val t)))
    rw [adj,a.isIntertwining]
  · funext v g h
    change F.pair (i (loc G z.val v g)) (ν (A.loc v g) (y.val (A.loc v h))) =
      f.pair (loc G z.val v g) (μ (A.loc v g) (a (y.val (A.loc v h))))
    rw [adj,a.isIntertwining]

theorem bijective (i : μ ⟶ ν) (r : ν ⟶ μ) (a : ν ⟶ μ) (j : μ ⟶ ν)
    (ri : ∀ x, r (i x) = x) (aj : ∀ x, a (j x) = x)
    (ia : ∀ x y, F.pair (i x) y = f.pair x (a y))
    (rj : ∀ x y, f.pair (r x) y = F.pair x (j y))
    (big : Bijective (compactCup J S')) : Bijective (compactCup G s) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro c hc
    obtain ⟨z,rfl⟩ := cls_surjective _ _ c
    apply split_zero G J i r ri
    apply big.1
    rw [map_zero]
    refine LinearMap.ext fun x => ?_
    rw [cup_adj G J s S' i a ia]
    change compactCup G s (compactClass G z) = 0 at hc
    rw [hc]
    rfl
  · intro ψ
    obtain ⟨c,hc⟩ := big.2 (ψ.comp (one N a))
    obtain ⟨z,rfl⟩ := cls_surjective _ _ c
    refine ⟨compactClass G (onCompact J G r z),LinearMap.ext fun x => ?_⟩
    rw [cup_adj J G S' s r j rj]
    change compactCup J S' (compactClass J z) = _ at hc
    rw [hc,LinearMap.comp_apply,one_split j a aj]

end ECPoints.Global.Split
#print axioms ECPoints.Global.Split.bijective
