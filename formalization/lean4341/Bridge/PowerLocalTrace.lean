import Bridge.PowerLocalPairing
import Bridge.SupportPolar
import Bridge.NorthDuality

/-!
# Poitou–Tate on the retained ordinary local classes

Exactness at local H¹ and injectivity of the traced compact cup identify
the image of global H¹ with its own orthogonal complement. Move the local
classes from the restricted group to the ordinary Tate representation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 2000
set_option synthInstance.maxHeartbeats 190000
namespace ECPoints.PowerLocal
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open ECPoints.Global.NorthBridge
open Selmer Primitive ContinuousFibre ResidualRows ArithDual Boundary
open ScalarRealization ScalarRealization.Compact
open Module Function
open scoped Topology ECPoints.Tate Classical

section Trace
variable {k V Γ T : Type} [Field k] [Finite k] [AddCommGroup V] [Module k V]
  [Group Γ] [TopologicalSpace Γ] [Fintype T]
  {A : Sites Γ T} [∀ v, TopologicalSpace (A.D v)]
  [StarRing k] [TrivialStar k] {f : Translation.Form k V}
  {ξ : Γ →* k} {μ : Representation k Γ V}
  (J : Diagram A μ (𝓝) (fun _ => 𝓝))
  (sim : ∀ g x y, f.pair (μ g x) (μ g y) = ξ g * f.pair x y)
  (H : Conditions ξ (𝓝)) (K : ∀ v, Conditions (ξ.comp (A.loc v)) (𝓝))
  (I : ∀ v, (K v).H2 →ₗ[k] k)
  (coh : Cohomology J sim H K I)

include coh in
theorem trace_iff (x : LocalH1 A μ (fun _ => 𝓝)) :
    x ∈ LinearMap.range (Global.Row.locate J) ↔
      ∀ y : PlaceH1 μ (𝓝), ∑ v, Global.Support.atPair J sim K I v
        (toPlace A μ (fun _ => 𝓝) v x)
        (toPlace A μ (fun _ => 𝓝) v (Global.Row.locate J y)) = 0 := by
  let kill := (Data.ofLocal A H K J.loc I coh.reciprocal).base_descends
  have hinj := traced_injective J kill sim
    (fun _ => scalar_kernel H K J.loc I coh.reciprocal (scalar_CD H coh.glcd) coh.exactness)
    coh.pt.1
  have e (y : PlaceH1 μ (𝓝)) :
      traced J kill sim (connecting J x) y = ∑ v, Global.Support.atPair J sim K I v
        (toPlace A μ (fun _ => 𝓝) v x)
        (toPlace A μ (fun _ => 𝓝) v (Global.Row.locate J y)) :=
    (Global.Row.trace_conn J sim kill x y).trans
      (Global.Support.as_sum J sim H K I coh.reciprocal x (Global.Row.locate J y))
  rw [Global.Row.locate_exact,LinearMap.mem_ker]
  constructor
  · intro h y
    rw [← e,h,map_zero]
    rfl
  · intro h
    apply hinj
    rw [map_zero]
    exact LinearMap.ext (fun y => (e y).trans (h y))

end Trace

section Change
variable {k V Γ : Type} [Field k] [AddCommGroup V] [Module k V]
  [Group Γ] [TopologicalSpace Γ] {L R : Γ →* Module.End k V}

def moveClass (e : L = R) : PlaceH1 L (𝓝) ≃ₗ[k] PlaceH1 R (𝓝) :=
  e ▸ LinearEquiv.refl _ _

theorem move_mk (e : L = R) (x : placeCycles L (𝓝)) (y : placeCycles R (𝓝))
    (eq : x.val = y.val) :
    moveClass e ((placeBoundaries L (𝓝)).mkQ x) = (placeBoundaries R (𝓝)).mkQ y := by
  subst R
  rw [Subtype.ext eq]
  rfl

variable [StarRing k] [TrivialStar k] {f : Translation.Form k V}
  {χ η : Γ →* k} (a : LC₁ (𝓝) L) (b : LC₁ (𝓝) R)
  (H : Conditions χ (𝓝)) (K : Conditions η (𝓝))
  (s : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
  (t : ∀ g x y, f.pair (R g x) (R g y) = η g * f.pair x y)
  (I : H.H2 →ₗ[k] k) (inj : Injective I)

include inj in
theorem move_cup (e : L = R) (c : χ = η) (x y : PlaceH1 L (𝓝)) :
    I (localCup a H s x y) = 0 ↔ localCup b K t (moveClass e x) (moveClass e y) = 0 := by
  subst R η
  exact (map_eq_zero_iff I inj)

end Change

section Trace
variable {k V Γ T : Type} [Field k] [Finite k] [AddCommGroup V] [Module k V]
  [Group Γ] [TopologicalSpace Γ] [Fintype T]
  {A : Sites Γ T} [∀ v, TopologicalSpace (A.D v)]
  [StarRing k] [TrivialStar k] {f : Translation.Form k V}
  {ξ : Γ →* k} {μ : Representation k Γ V}
  (J : Diagram A μ (𝓝) (fun _ => 𝓝))
  (sim : ∀ g x y, f.pair (μ g x) (μ g y) = ξ g * f.pair x y)
  (H : Conditions ξ (𝓝)) (K : ∀ v, Conditions (ξ.comp (A.loc v)) (𝓝))
  (I : ∀ v, (K v).H2 →ₗ[k] k)
  (coh : Cohomology J sim H K I)

variable {X : Type} [AddCommGroup X] [Module k X]
  {Y : T → Type} [∀ v, AddCommGroup (Y v)] [∀ v, Module k (Y v)]
  (g : PlaceH1 μ (𝓝) ≃ₗ[k] X)
  (e : ∀ v, HAt A μ (fun _ => 𝓝) v ≃ₗ[k] Y v)
  (r : X →ₗ[k] ∀ v, Y v)
  (P : ∀ v, Y v → Y v → Prop)

include coh in
theorem trace_iso
    (loc : ∀ (z : placeCycles μ (𝓝)) v, e v (toPlace A μ (fun _ => 𝓝) v
      (localClass A μ (fun _ => 𝓝) (restricted J z))) =
        r (g ((placeBoundaries μ (𝓝)).mkQ z)) v)
    (cup : ∀ v x y, I v (localCup (J.action v) (K v) (f := f) (fun g => sim (A.loc v g)) x y) = 0 ↔ P v (e v x) (e v y)) :
    ∃ B : ∀ v, Y v →ₗ[k] Y v →ₗ[k] k,
      (∀ v x y, B v x y = 0 ↔ P v x y) ∧
      ∀ x, x ∈ LinearMap.range r ↔ ∀ y, ∑ v, B v (x v) (r y v) = 0 := by
  let F := Global.Support.atPair J sim K I
  let B (v : T) := ((F v).compl₁₂ (e v).symm.toLinearMap (e v).symm.toLinearMap)
  let t := (localEquiv A μ (fun _ => 𝓝)).trans (LinearEquiv.piCongrRight e)
  have he (y : PlaceH1 μ (𝓝)) : t (Global.Row.locate J y) = r (g y) := by
    obtain ⟨z,rfl⟩ := (placeBoundaries μ (𝓝)).mkQ_surjective y
    exact funext (loc z)
  have hb (v : T) (x y : LocalH1 A μ (fun _ => 𝓝)) :
      B v (t x v) (t y v) =
      F v (toPlace A μ (fun _ => 𝓝) v x) (toPlace A μ (fun _ => 𝓝) v y) := by
    let u := toPlace A μ (fun _ => 𝓝) v
    change F v ((e v).symm ((e v) (u x))) ((e v).symm ((e v) (u y))) = _
    rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  refine ⟨B,?_,?_⟩
  · intro v x y
    have h := cup v ((e v).symm x) ((e v).symm y)
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at h
    exact h
  intro x
  obtain ⟨x,rfl⟩ := t.surjective x
  have hx : t x ∈ LinearMap.range r ↔ x ∈ LinearMap.range (Global.Row.locate J) := by
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨y,rfl⟩ := g.surjective y
      exact ⟨y,t.injective ((he y).trans hy)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,(he y).symm⟩
  rw [hx,trace_iff J sim H K I coh]
  have eq (y : PlaceH1 μ (𝓝)) :
      (∑ v, B v (t x v) (r (g y) v)) =
      ∑ v, F v (toPlace A μ (fun _ => 𝓝) v x)
        (toPlace A μ (fun _ => 𝓝) v (Global.Row.locate J y)) := by
    rw [← he y]
    exact Finset.sum_congr rfl (fun v _ => hb v _ _)
  constructor
  · intro h' y
    obtain ⟨y,rfl⟩ := g.surjective y
    exact (eq y).trans (h' y)
  · intro h' y
    exact (eq y).symm.trans (h' _)

end Trace

section Trace
variable {k V Γ T : Type} [Field k] [Finite k] [AddCommGroup V] [Module k V]
  [Group Γ] [TopologicalSpace Γ] [Fintype T]
  {A : Sites Γ T} [∀ v, TopologicalSpace (A.D v)]
  [StarRing k] [TrivialStar k] {f : Translation.Form k V}
  {ξ : Γ →* k} {μ : Representation k Γ V}
  (J : Diagram A μ (𝓝) (fun _ => 𝓝))
  (sim : ∀ g x y, f.pair (μ g x) (μ g y) = ξ g * f.pair x y)
  (H : Conditions ξ (𝓝)) (K : ∀ v, Conditions (ξ.comp (A.loc v)) (𝓝))
  (I : ∀ v, (K v).H2 →ₗ[k] k)
  (coh : Cohomology J sim H K I)

variable {X : Type} [AddCommGroup X] [Module k X]
  (g : PlaceH1 μ (𝓝) ≃ₗ[k] X)
  (R : ∀ v, A.D v →* Module.End k V) (η : ∀ v, A.D v →* k)
  (u : ∀ v, LC₁ (𝓝) (R v)) (L : ∀ v, Conditions (η v) (𝓝))
  (t : ∀ v a x y, f.pair (R v a x) (R v a y) = η v a * f.pair x y)
  (r : X →ₗ[k] ∀ v, PlaceH1 (R v) (𝓝))

include coh in
theorem trace_change
    (e : ∀ v, μ.comp (A.loc v) = R v)
    (c : ∀ v, ξ.comp (A.loc v) = η v)
    (loc : ∀ (z : placeCycles μ (𝓝)) v, ∃ a : placeCycles (R v) (𝓝),
      a.val = z.val ∘ A.loc v ∧
      r (g ((placeBoundaries μ (𝓝)).mkQ z)) v = (placeBoundaries (R v) (𝓝)).mkQ a) :
    ∃ B : ∀ v, PlaceH1 (R v) (𝓝) →ₗ[k] PlaceH1 (R v) (𝓝) →ₗ[k] k,
      (∀ v x y, B v x y = 0 ↔ localCup (u v) (L v) (t v) x y = 0) ∧
      ∀ x, x ∈ LinearMap.range r ↔ ∀ y, ∑ v, B v (x v) (r y v) = 0 := by
  refine trace_iso J sim H K I coh g (fun v => moveClass (e v)) r
    (fun v x y => localCup (u v) (L v) (t v) x y = 0) ?_ ?_
  · intro z v
    obtain ⟨a,ha,h⟩ := loc z v
    let w := restricted J z
    let b : placeCycles (μ.comp (A.loc v)) (𝓝) :=
      ⟨w.val v,w.property.1 v,congrFun w.property.2 v⟩
    exact (move_mk (e v) b a ha.symm).trans h.symm
  · intro v x y
    exact move_cup (J.action v) (u v) (K v) (L v) (fun a => sim (A.loc v a))
      (t v) (I v) (coh.invariant v) (e v) (c v) x y

end Trace

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) {s : Set Nat.Primes}
  (hs : Allowed E p s) (hp : p ∈ s) (M : Global.Prime.Marks s)

local notation "k" => ZMod p
local notation "A" => Global.Prime.sites point M
local notation "μ" => ECPoints.Global.NorthBridge.action E p hs
local notation "J" => diagram E p hs M
local notation "H" => Global.Prime.globalConditions hp
local notation "K" => Global.Prime.localConditions point hp
local notation "b" => coordinates p
local notation "σ" => action_sim E p hs (b) hp

def localize (s : Set Nat.Primes) :
    unramifiedOutside E p s →ₗ[ZMod p] (∀ v : s, Curve.classesAt E p v.val) :=
  LinearMap.pi fun v => (Curve.restrictAt E p v.val).domRestrict _

theorem localize_val (s : Set Nat.Primes) (x : unramifiedOutside E p s) (v : s) :
    localize E p s x v = Curve.restrictAt E p v.val x.val := by
  rw [localize,LinearMap.pi_apply,LinearMap.domRestrict_apply]

theorem row_mk (z : placeCycles (μ) (𝓝)) :
    (rowEquiv E p hs ((placeBoundaries (μ) (𝓝)).mkQ z)).val =
      (FibreSubgroup.boundaries (Curve.residual E p) (𝓝)).mkQ (inflateCycle E p hs z) :=
  (h1Equiv_val E p hs (Local.Unramified.archiveEquiv (μ) ((placeBoundaries (μ) (𝓝)).mkQ z))).trans
    ((congrArg (inflate E p hs) (Local.Unramified.archiveEquiv_mk z)).trans
      (inflate_mk E p hs z))

variable [Fintype s] (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
local notation "I" => Global.Prime.invariant point hp odd

include hs hp M odd hi in
theorem global_perp :
    ∃ B : ∀ v : s, Curve.classesAt E p v.val →ₗ[ZMod p]
        Curve.classesAt E p v.val →ₗ[ZMod p] ZMod p,
      (∀ v x y, B v x y = 0 ↔ Curve.localPairing E p v.val (b) x y = 0) ∧
      ∀ x, x ∈ LinearMap.range (localize E p s) ↔
        ∀ y, ∑ v, B v (x v) (localize E p s y v) = 0 := by
  have h := kummer_duality E p hs hp M (b) odd hi
  refine trace_change (f := Curve.volume p (b)) (J) (σ) (H) (K) (I) h (rowEquiv E p hs)
    (fun v => Curve.localRep E p v.val) (fun v => Curve.localScalar p v.val)
    (fun v => Curve.local_lc E p v.val) (fun v => Curve.scalar_conditions p v.val)
    (fun v => Curve.volume_sim E p v.val (b)) (localize E p s)
    (fun v => action_prime E p hs v.val) (fun v => Global.Prime.scalar point hp v.val) ?_
  intro z v
  refine ⟨Curve.restrictedCycle E p v.val (inflateCycle E p hs z),inflate_at E p hs M z v,?_⟩
  exact (localize_val E p s (rowEquiv E p hs ((placeBoundaries (μ) (𝓝)).mkQ z)) v).trans
    ((congrArg (Curve.restrictAt E p v.val) (row_mk E p hs z)).trans
      (Curve.restrictAt_mk E p v.val (inflateCycle E p hs z)))

end ECPoints.PowerLocal
#print axioms ECPoints.PowerLocal.global_perp
#print axioms ECPoints.PowerLocal.trace_iff
