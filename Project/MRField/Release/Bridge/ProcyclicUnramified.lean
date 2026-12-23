import MRField.Release.Bridge.ProcyclicPowers
import MRField.Release.Bridge.UnramifiedCycles

/-!
# Unramified local primitives for arbitrary finite modules

If the cochain factors through the arithmetic degree in both variables,
so does a primitive. The action on the entire module need not factor.
The cocycle relation forces the action on the cocycle values to factor,
and the Frobenius-zero primitive stays in their additive span.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ECPoints.Global.Procyclic
open OAI.NumberTheory.Transcendence
open Function Selmer Selmer.Bar Selmer.Primitive
open ECPoints.Local.Unramified
open scoped Topology

local notation "Γ" => Multiplicative ZHat

variable {k G H V : Type} [CommRing k] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module k V] {L : G →* Module.End k V} {z : G → G → V}

/-- The cochain is constant on the two-variable fibres of a homomorphism. -/
def Factors₂ {A B W : Type} [Group A] [Group B] (d : A →* B) (w : A → A → W) : Prop :=
  ∀ {g g' h h'}, d g = d g' → d h = d h' → w g h = w g' h'

namespace Cycle

theorem pull [Group H] [TopologicalSpace H] (C : Cycle L z) (r : H →* G)
    (hr : Continuous r) : Cycle (L.comp r) (fun g h => z (r g) (r h)) where
  act g := hr.continuousAt (C.act (r g))
  lc g h := by
    obtain ⟨U,hU,W,hW,hz⟩ := C.lc (r g) (r h)
    exact ⟨r ⁻¹' U, hr.continuousAt hU, r ⁻¹' W, hr.continuousAt hW,
      fun x hx y hy => hz _ hx _ hy⟩
  cocycle := by
    funext g h i
    simpa only [d2, MonoidHom.comp_apply, map_mul, Pi.zero_apply] using
      congrFun (congrFun (congrFun C.cocycle (r g)) (r h)) (r i)

omit [TopologicalSpace G] in
theorem act_value [Group H] {d : G →* H} (hc : d2 L z = 0) (hz : Factors₂ d z)
    {g g' : G} (e : d g = d g') (a b : G) : L g (z a b) = L g' (z a b) := by
  have rel (x : G) : L x (z a b) + z x (a*b) = z (x*a) b + z x a := by
    simpa only [d2, Pi.zero_apply, sub_add_eq_add_sub, sub_sub, sub_eq_zero] using
      congrFun (congrFun (congrFun hc x) a) b
  have h := rel g
  rw [hz (h := a*b) e rfl, hz (g := g*a) (g' := g'*a) (h := b)
    (by rw [map_mul,map_mul,e]) rfl, hz (h := a) e rfl] at h
  exact add_right_cancel (h.trans (rel g').symm)

/-- A primitive zero at Frobenius lies in every subtraction-closed set
containing the values of the cochain. -/
theorem primitive_induction {A : Γ →* Module.End k V} {w : Γ → Γ → V} {b : Γ → V}
    (hb : LC₁ (𝓝) b) (db : d1 A b = w) (bf : b (Multiplicative.ofAdd 1) = 0)
    (P : V → Prop) (hsub : ∀ {x y}, P x → P y → P (x-y)) (hw : ∀ g h, P (w g h))
    (x : Γ) : P (b x) := by
  obtain ⟨t,rfl⟩ := Multiplicative.ofAdd.surjective x
  have lc := ((IsLocallyConstant.iff_eventually_eq _).mpr hb).comp_continuous continuous_ofAdd
  have closed : IsClosed {y : ZHat | P (b (Multiplicative.ofAdd y))} :=
    ⟨lc {v | P v}ᶜ⟩
  refine ZHat.denseRange_natCast.induction_on t closed ?_
  intro n
  induction n with
  | zero =>
    have e : b 1 = w 1 1 := by
      simpa [d1] using congrFun (congrFun db 1) 1
    rw [Nat.cast_zero,ofAdd_zero,e]
    exact hw 1 1
  | succ n ih =>
    have step (x : Γ) : b (x * Multiplicative.ofAdd 1) =
        b x - w x (Multiplicative.ofAdd 1) := by
      have t := congrFun (congrFun db x) (Multiplicative.ofAdd 1)
      rw [d1,bf,map_zero] at t
      rw [← t]
      abel
    rw [Nat.cast_succ,ofAdd_add,step]
    exact hsub ih (hw _ _)


variable [Finite V]

/-- The action may be ramified. Only the two-cochain has to be inflated. -/
theorem primitive_over_degree (C : Cycle L z) (d : G →* Γ)
    (s : Γ →* G) (hs : Continuous s) (split : ∀ x, d (s x) = x)
    (hz : Factors₂ d z) :
    ∃ b : Γ → V, LC₁ (𝓝) b ∧ d1 L (b ∘ d) = z ∧
      b (Multiplicative.ofAdd 1) = 0 ∧ b 1 = z 1 1 := by
  obtain ⟨b,hb,db,bf,b1⟩ := (C.pull s hs).exists_primitive 0
  refine ⟨b,hb,?_,bf,by simpa only [map_one] using b1⟩
  funext g h
  have act : L g (b (d h)) = L (s (d g)) (b (d h)) := by
    refine primitive_induction hb db bf (fun v => L g v = L (s (d g)) v)
      (fun hx hy => by rw [map_sub,map_sub,hx,hy]) ?_ (d h)
    exact fun x y => act_value C.cocycle hz (split (d g)).symm (s x) (s y)
  have e := congrFun (congrFun db (d g)) (d h)
  rw [d1, MonoidHom.comp_apply, hz (split (d g)) (split (d h))] at e
  rw [d1, Function.comp_apply, Function.comp_apply, Function.comp_apply, map_mul,act,e]

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {I : Subgroup G} {F : G}

/-- An unramified primitive for the archive's local degree data. -/
theorem unramified (C : Cycle L z) (D : Degree I F) (hz : Factors₂ D.d z) :
    ∃ b : G → V, LC₁ (𝓝) b ∧ d1 L b = z ∧ b F = 0 ∧
      (∀ i ∈ I, b i = z 1 1) ∧ (∀ g i, i ∈ I → b (g*i) = b g) := by
  obtain ⟨b,hb,db,bf,b1⟩ := C.primitive_over_degree D.d (ZHat.powHom F)
    (ZHat.continuous_powHom F) (fun x => D.section_apply x.toAdd) hz
  refine ⟨b ∘ D.d,fun g => D.cont.continuousAt (hb (D.d g)),db,?_,?_,?_⟩
  · rw [Function.comp_apply,D.frob,bf]
  · intro i hi
    rw [Function.comp_apply,D.trivial.mpr hi,b1]
  · intro g i hi
    rw [Function.comp_apply,Function.comp_apply,map_mul,D.trivial.mpr hi,mul_one]

end Cycle

section Restriction
variable [Group H] [TopologicalSpace H] {I : Subgroup H} {F : H}

omit [TopologicalSpace G] [AddCommGroup V] in
/-- A localization killing inertia factors through the arithmetic degree. -/
theorem factors_of_kills (D : Degree I F) (r : H →* G)
    (hr : ∀ i ∈ I, r i = 1) (w : G → G → V) :
    Factors₂ D.d (fun x y => w (r x) (r y)) := by
  have aux {x y : H} (e : D.d x = D.d y) : r x = r y := by
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
    apply hr
    rw [← D.trivial, map_mul, map_inv, e, inv_mul_cancel]
  intro _ _ _ _ e e'
  exact congrArg₂ w (aux e) (aux e')

variable [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] [Finite V]

/-- Off-support localization into a quotient killing inertia. -/
theorem Cycle.pull_unramified (C : Cycle L z) (D : Degree I F) (r : H →* G)
    (hr : Continuous r) (hi : ∀ i ∈ I, r i = 1) :
    ∃ b : H → V, LC₁ (𝓝) b ∧ d1 (L.comp r) b = (fun g h => z (r g) (r h)) ∧
      b F = 0 ∧ (∀ i ∈ I, b i = z 1 1) ∧ (∀ g i, i ∈ I → b (g*i) = b g) := by
  simpa only [map_one] using (C.pull r hr).unramified D (factors_of_kills D r hi z)

end Restriction
end ECPoints.Global.Procyclic
#print axioms ECPoints.Global.Procyclic.Cycle.primitive_over_degree
#print axioms ECPoints.Global.Procyclic.Cycle.unramified
#print axioms ECPoints.Global.Procyclic.Cycle.pull_unramified
