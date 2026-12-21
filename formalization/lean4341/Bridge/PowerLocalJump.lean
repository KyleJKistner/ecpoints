import Bridge.PowerLocalTrace
import Bridge.PowerLocalPerp

/-!
# The dimension jump at a width-one prime of the higher diagram

Relax one selected condition in the actual absolute residual Selmer
space. The local image is its own perpendicular and hence is one of
the two axes at an effective prime of width one. An increase is
equivalent to vanishing of every localization before the change.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 750000
namespace ECPoints.PowerLocal.Presentation
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Global.NorthBridge
open Selmer Primitive ContinuousFibre ResidualRows ArithDual
open Function Module
open scoped Topology ECPoints.Tate Classical

section Criteria

variable {k S X : Type} [Field k] [Fintype S] [AddCommGroup X] [Module k X]
  {V : S → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module k (V v)]
  [∀ v, Finite (V v)]
  (W : ∀ v, Submodule k (V v)) (r : X →ₗ[k] ∀ v, V v)
  (P : ∀ v, V v → V v → Prop)

theorem relaxed_criteria
    (self : ∀ v x, x ∈ W v ↔ ∀ y ∈ W v, P v x y)
    (perfect : ∀ v x, (∀ y, P v x y) → x = 0)
    (duality : ∃ B : ∀ v, V v →ₗ[k] V v →ₗ[k] k,
      (∀ v x y, B v x y = 0 ↔ P v x y) ∧
      ∀ x, x ∈ LinearMap.range r ↔ ∀ y, ∑ v, B v (x v) (r y v) = 0)
    (v : S) (Z : Submodule k (V v)) (e : Z = relaxedImage W r v) (x : V v) :
    x ∈ Z ↔ ∀ y ∈ Z, P v x y := by
  subst Z
  obtain ⟨B,hB,pt⟩ := duality
  have binj (w : S) : Injective (B w) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    exact perfect w a (fun y => (hB w a y).mp (LinearMap.congr_fun ha y))
  have hs (w : S) (a) : a ∈ W w ↔ ∀ y ∈ W w, B w a y = 0 := by
    simp only [hB]
    exact self w a
  rw [relaxed_perp B binj W hs r pt]
  simp only [hB]

end Criteria

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d : ℕ}
  {α : North.GQ →* Multiplicative (ZMod (p.val^(d+1)))}
  (D : Presentation E p d α) (K : Coef.Model p.val (p.val^(d+1)))
  (quiet : Set D.s) (hquiet : ∀ v ∈ quiet, Quiet E p v.val)
  (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
  (q : Nat.Primes) (hq : q ∈ MarkedData.active E p α)

local notation "F" => ZMod p
local notation "L" => D.conditions K quiet
local notation "r" => Curve.restrictAt E p q
local notation "U" => Curve.unramifiedAt E p q
local notation "S" => D.previous K quiet q
local notation "T" => D.current K quiet
local notation "R" => D.relaxed K quiet q
local notation "Y" => Submodule.map (r) (R)
local notation "G" => Higher.diagram E p d D.hp D.good K D.χ D.lc D.M quiet
local notation "b" => coordinates p

theorem range_atPrime (A : Submodule (ZMod p) (Curve.classesAt E p q)) :
    (D.atPrime K quiet q A).map (r) = (Y) ⊓ A := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨h₁,h₂⟩ := (D.atPrime_iff K quiet q A y).mp hy
    exact ⟨⟨y,(D.atPrime_iff K quiet q ⊤ y).mpr ⟨Submodule.mem_top,h₂⟩,rfl⟩,h₁⟩
  · rintro ⟨⟨y,hy,rfl⟩,ha⟩
    exact ⟨y,(D.atPrime_iff K quiet q A y).mpr
      ⟨ha,((D.atPrime_iff K quiet q ⊤ y).mp hy).2⟩,rfl⟩

theorem range_relaxed (v : D.s) :
    (D.relaxed K quiet v.val).map (Curve.restrictAt E p v.val) =
      relaxedImage (V := fun w : D.s => Curve.classesAt E p w.val) (fun w : D.s => (L) w.val) (localize E p D.s) v := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have h := ((D.atPrime_iff K quiet v.val ⊤ y).mp hy).2
    have h₀ : y ∈ unramifiedOutside E p D.s := by
      apply (outside_iff E p y).mpr
      intro q hq
      rw [← D.outside q K quiet hq]
      exact h q (fun e => hq (e.symm ▸ v.property))
    refine ⟨⟨y,h₀⟩,?_,rfl⟩
    exact fun w hw => h w.val (fun e => hw (Subtype.ext e))
  · rintro ⟨y,hy,rfl⟩
    refine ⟨y.val,(D.atPrime_iff K quiet v.val ⊤ y.val).mpr ⟨Submodule.mem_top,?_⟩,rfl⟩
    intro q hq
    by_cases h : q ∈ D.s
    · change ∀ w : D.s, w ≠ v → Curve.restrictAt E p w.val y.val ∈ (L) w.val at hy
      exact hy ⟨q,h⟩ (fun he => hq (congrArg Subtype.val he))
    · rw [D.outside q K quiet h]
      exact (outside_iff E p y.val).mp y.property q h

include odd hi in
theorem image_perp (P : ∀ w : D.s, Submodule (ZMod p) (Curve.classesAt E p w.val))
    (hP : ∀ w x, x ∈ P w ↔ ∀ y ∈ P w, Curve.localPairing E p w.val (b) x y = 0)
    (v : D.s) (Z : Submodule (ZMod p) (Curve.classesAt E p v.val))
    (e : Z = relaxedImage (V := fun w : D.s => Curve.classesAt E p w.val) P (localize E p D.s) v)
    (x : Curve.classesAt E p v.val) :
    x ∈ Z ↔ ∀ y ∈ Z, Curve.localPairing E p v.val (b) x y = 0 := by
  let := D.finite.fintype
  let finV : ∀ w : D.s, Finite (Curve.classesAt E p w.val) := fun w => Curve.finite_at E p w.val
  refine @relaxed_criteria (ZMod p) D.s (unramifiedOutside E p D.s) _ _ _ _
    (fun w : D.s => Curve.classesAt E p w.val) _ _ finV P (localize E p D.s)
    (fun w a c => Curve.localPairing E p w.val (b) a c = 0) hP ?_
    (global_perp E p (allowed_good E p D.hp D.good) D.hp D.M odd hi) v Z e x
  intro w a h
  apply Curve.cup_at E p w.val (b)
  rw [map_zero]
  exact LinearMap.ext h

include hquiet odd hi in
theorem relaxed_self (v : D.s) (x : Curve.classesAt E p v.val) :
    let Z := (D.relaxed K quiet v.val).map (Curve.restrictAt E p v.val)
    x ∈ Z ↔ ∀ y ∈ Z, Curve.localPairing E p v.val (b) x y = 0 := by
  exact D.image_perp odd hi (fun w => (L) w.val)
    (fun w a => D.condition_perp K quiet hquiet odd w a) v _ (D.range_relaxed K quiet v) x

variable (width : MarkedData.width E p q = 1)
  {j : ℕ} (card : Nat.card (inertiaImage p d α q) = p.val^j)
  (f : GLoc q) (hf : Froben q f) (eff : effective p q d K α j f)

include hquiet odd hq width card hf eff in
theorem axes_of_perp (Z : Submodule (ZMod p) (Curve.classesAt E p q))
    (perp : ∀ x, x ∈ Z ↔ ∀ y ∈ Z, Curve.localPairing E p q (b) x y = 0) :
    Z = (U) ∨ Z = (L) q := by
  let := Curve.finite_at E p q
  let P := post (Curve.localLine p q).toLinearMap (Curve.localPairing E p q (b))
  have zero (x y) : P x y = 0 ↔ Curve.localPairing E p q (b) x y = 0 :=
    map_eq_zero_iff _ (Curve.localLine p q).injective
  have sym (x y) : P x y = P y x :=
    congrArg (Curve.localLine p q) (symmetric_cup (Curve.local_lc E p q)
      (Curve.scalar_conditions p q) (Curve.volume_sim E p q (b)) x y)
  have hn : q ≠ p := fun h => hq.1 (.inl h)
  have comp := (D.active_split q K quiet hquiet hq odd card f hf).1.mpr eff
  apply split_axis P sym (Global.Arithmetic.two_ne_zero odd) (U) ((L) q) Z comp
    ((D.active_rank q K quiet hquiet hq).trans width)
  · intro x
    simp only [zero]
    exact Curve.unramified_perp E p q (b) odd hn.symm x
  · intro x
    simp only [zero]
    exact D.condition_perp K quiet hquiet odd (D.site q hq) x
  · intro x
    simp only [zero]
    exact perp x

include hquiet odd hi hq width card hf eff in
theorem effective_axes : (Y) = (U) ∨ (Y) = (L) q :=
  D.axes_of_perp K quiet hquiet odd q hq width card f hf eff (Y)
    (D.relaxed_self K quiet hquiet odd hi (D.site q hq))

include hquiet odd hq width card hf eff in
/-- The other conditions may still include unexposed primes. -/
theorem jump_of_perp (A : Submodule (ZMod p) (Curve.residualH1 E p))
    (Z B : Submodule (ZMod p) (Curve.classesAt E p q)) (n : ℕ)
    (hb : finrank (ZMod p) A + finrank (ZMod p) B = n + finrank (ZMod p) (A.map (r)))
    (hold : A.map (r) = Z ⊓ (U)) (hnew : B = Z ⊓ (L) q)
    (perp : ∀ x, x ∈ Z ↔ ∀ y ∈ Z, Curve.localPairing E p q (b) x y = 0) :
    ((∀ x ∈ A, (r) x = 0) ∧ n = finrank (ZMod p) A + 1) ∨
    ((∃ x ∈ A, (r) x ≠ 0) ∧ finrank (ZMod p) A = n + 1) := by
  have comp := (D.active_split q K quiet hquiet hq odd card f hf).1.mpr eff
  have hn : q ≠ p := fun h => hq.1 (.inl h)
  have hg : Ramification.Good E q := by_contra fun h => hq.1 (.inr h)
  have du : finrank (ZMod p) (U) = 1 := (Curve.unramified_good_frob E p q hn hg).trans width
  have dw := (D.active_rank q K quiet hquiet hq).trans width
  rcases D.axes_of_perp K quiet hquiet odd q hq width card f hf eff Z perp with hu | hw
  · rw [hold,hnew,hu,inf_idem,comp.symm.inf_eq_bot,finrank_bot,du,add_zero] at hb
    refine .inr ⟨?_,hb⟩
    have nz : A.map (r) ≠ ⊥ := by
      rw [hold,hu,inf_idem]
      intro e
      rw [e,finrank_bot] at du
      contradiction
    obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    exact ⟨x,hx,h⟩
  · rw [hold,hnew,hw,inf_idem,comp.inf_eq_bot,finrank_bot,dw,add_zero] at hb
    refine .inl ⟨?_,hb.symm⟩
    rw [hw,comp.inf_eq_bot] at hold
    exact fun x hx => (Submodule.eq_bot_iff _).mp hold _ ⟨x,hx,rfl⟩

include hquiet odd hi hq width card hf eff in
theorem effective_jump :
    ((∀ x ∈ (S), (r) x = 0) ∧
      finrank (ZMod p) (GlobalSelmer (G)) = finrank (ZMod p) (S) + 1) ∨
    ((∃ x ∈ (S), (r) x ≠ 0) ∧
      finrank (ZMod p) (S) = finrank (ZMod p) (GlobalSelmer (G)) + 1) := by
  refine D.jump_of_perp K quiet hquiet odd q hq width card f hf eff (S) (Y) ((T).map (r)) _
    (D.change_formula K quiet q) (D.range_atPrime K quiet q (U)) ?_
    (D.relaxed_self K quiet hquiet odd hi (D.site q hq))
  rw [D.current_at K quiet q,D.range_atPrime]

end ECPoints.PowerLocal.Presentation

#print axioms ECPoints.PowerLocal.Presentation.relaxed_self
#print axioms ECPoints.PowerLocal.Presentation.effective_jump
