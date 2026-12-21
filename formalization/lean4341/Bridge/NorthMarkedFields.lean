import Bridge.NorthSwitchFields

/-!
# Marked characters and retained local profiles of switch families

The marked-character and profile definitions here are definitionally
compatible with the marked-extension statement. The profile theorem
is parameterized by its constructor so it can be used without an
import of the statement file. All statements concern finite families,
with no density or limiting assertion.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate

open Additive Selmer.Primitive

open Selmer Selmer.SwitchRing Selmer.SwitchRing.Frame.Arithmetic

namespace MarkedData
abbrev Shape (G : Type) [CommGroup G] :=
  letI : TopologicalSpace G := ⊥
  {f : North.GQ →* G // Continuous f ∧ Surjective f}

variable {G : Type} [CommGroup G]

def mark (f : North.GQ →* G) (lc : IsLocallyConstant f) (sur : Surjective f) : Shape G :=
  letI : TopologicalSpace G := ⊥
  ⟨f,lc.continuous,sur⟩

abbrev field (f : Shape G) := Record.cut f.val

lemma lc (f : Shape G) : IsLocallyConstant f.val := by
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  exact (IsLocallyConstant.iff_continuous _).mpr f.property.1

def bad (E : WeierstrassCurve ℚ) (p q : Nat.Primes) : Prop :=
  q = p ∨ ¬ Ramification.Good E q

def ramified (q : Nat.Primes) (f : North.GQ →* G) : Prop :=
  ∃ g ∈ North.inertia q, (f.comp (North.loc q)) g ≠ 1

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)

def width (q : Nat.Primes) : ℕ :=
  Module.finrank (ZMod p) (LinearMap.ker (localRep E p q (North.frob q) - 1))

lemma quiet_width {q : Nat.Primes} (h : Quiet E p q) : width E p q = 0 := by
  have hb : LinearMap.ker (localRep E p q (North.frob q) - 1) = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun x hx => h.fixed x ?_
    exact sub_eq_zero.mp hx
  rw [width,hb]
  simp

def active (f : North.GQ →* G) : Set Nat.Primes :=
  {q | ¬ bad E p q ∧ ramified q f ∧ 0 < width E p q}

abbrev Package (E : WeierstrassCurve ℚ) (p : Nat.Primes) (G : Type) [CommGroup G]
    (A : Sort*) :=
  (a : Set Nat.Primes) → ((q : Nat.Primes) → q ∈ a ∨ bad E p q → (North.GLoc q →* G)) → A

variable {A : Sort*}

def profile (mk : Package E p G A) (f : North.GQ →* G) : A :=
  mk (active E p f) (fun q _ => f.comp (North.loc q))

lemma same_profile {f g : North.GQ →* G} (mk : Package E p G A)
    (ha : active E p f = active E p g)
    (he : ∀ q, q ∈ active E p f ∨ bad E p q → f.comp (North.loc q) = g.comp (North.loc q)) :
    profile E p mk f = profile E p mk g := by
  have h : (fun q (_ : q ∈ active E p f ∨ bad E p q) => f.comp (North.loc q)) =
      (fun q (_ : q ∈ active E p f ∨ bad E p q) => g.comp (North.loc q)) := by
    funext q hq
    exact he q hq
  unfold profile
  rw [h,ha]

def levelEquiv (p : Nat.Primes) :
    Multiplicative (ZMod p) ≃* Multiplicative (ZMod (p.val ^ (0+1))) :=
  AddEquiv.toMultiplicative (ZMod.ringEquivCongr (pow_one p.val).symm).toAddEquiv

end MarkedData
open MarkedData
namespace Pairs
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
  {t : Set Nat.Primes} {ι : Type} (B : Pairs E p t ι)
  (χ : Additive (GKS (supQ t)) →+ Fin p.val)
  (hc : LC₁ (𝓝) (fun g => χ (ofMul g)))
local notation "R" => GKS (supQ B.support)
local notation "F" => Fin p.val

variable [Fintype ι]
open scoped Fin.CommRing

variable (e : ι → Fin p.val)
local notation "C" => Multiplicative (ZMod p)
local notation "C₀" => Multiplicative (ZMod (p.val ^ (0+1)))

def marked (i : ι) (h : LC₁ (𝓝) (fun g => χ (ofMul g))) : Shape C :=
  mark _ (B.cyclic_lc χ h e) (B.cyclic_onto χ e i)

def level : North.GQ →* C₀ := (MarkedData.levelEquiv p).toMonoidHom.comp (B.cyclic χ e)

theorem level_one (g : North.GQ) : B.level χ e g = 1 ↔ B.cyclic χ e g = 1 :=
  map_eq_one_iff (MarkedData.levelEquiv p) (MarkedData.levelEquiv p).injective

def markedLevel (i : ι) (h : LC₁ (𝓝) (fun g => χ (ofMul g))) : Shape C₀ :=
  mark (B.level χ e) ((B.cyclic_lc χ h e).comp (MarkedData.levelEquiv p))
    ((MarkedData.levelEquiv p).surjective.comp (B.cyclic_onto χ e i))

theorem marked_field (i : ι) (h : LC₁ (𝓝) (fun g => χ (ofMul g))) :
    field (B.marked χ e i h) = B.extension χ e := rfl

theorem level_kernel : (B.level χ e).ker = (B.cyclic χ e).ker := by
  ext g
  exact B.level_one χ e g

theorem level_field (i : ι) (h : LC₁ (𝓝) (fun g => χ (ofMul g))) :
    field (B.markedLevel χ e i h) = B.extension χ e :=
  congrArg IntermediateField.fixedField (B.level_kernel χ e)

theorem cyclic_same_loc (d : ι → F) {q : Nat.Primes} (hq : q ∈ t) :
    (B.cyclic χ e).comp (North.loc q) = (B.cyclic χ d).comp (North.loc q) := by
  ext j
  apply Multiplicative.toAdd.injective
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,cyclic_value,cyclic_value,
    loc_square,B.total_loc χ e hq,B.total_loc χ d hq]

theorem cyclic_ramified (q : Nat.Primes) (hq : q ∉ B.selected) :
    ramified q (B.cyclic χ e) ↔
      ∃ j ∈ North.inertia q, χ (ofMul (Prime.loc point t q j)) ≠ 0 := by
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [MonoidHom.comp_apply,Ne,cyclic_loc,B.other_inertia χ e hq hj]

theorem cyclic_active (q : Nat.Primes) :
    q ∈ active E p (B.cyclic χ e) ↔ ¬ bad E p q ∧
      (∃ j ∈ North.inertia q, χ (ofMul (Prime.loc point t q j)) ≠ 0) ∧ 0 < width E p q := by
  change (¬ bad E p q ∧ ramified q (B.cyclic χ e) ∧ 0 < width E p q) ↔ _
  by_cases hq : q ∈ B.selected
  · simp only [quiet_width E p (B.selected_quiet q hq),lt_self_iff_false,and_false]
  · rw [B.cyclic_ramified χ e q hq]

theorem cyclic_active_mem {q : Nat.Primes} (h : q ∈ active E p (B.cyclic χ e)) : q ∈ t := by
  obtain ⟨j,hj,hne⟩ := ((B.cyclic_active χ e q).mp h).2.1
  exact by_contra (fun hn => hne (old_inertia χ hn hj))

theorem level_active : active E p (B.level χ e) = active E p (B.cyclic χ e) := by
  ext q
  simp only [active,Set.mem_ofPred_eq,ramified,MonoidHom.comp_apply,Ne,B.level_one]

variable (d : ι → Fin p.val) (hp : p ∈ t) (good : ∀ q ∉ t, Ramification.Good E q)

include hp good in
theorem cyclic_retained {q : Nat.Primes} (h : q ∈ active E p (B.cyclic χ e) ∨ bad E p q) : q ∈ t := by
  rcases h with h | (h|h)
  · exact B.cyclic_active_mem χ e h
  · rwa [h]
  · exact by_contra fun hq => h (good q hq)

include hp good in
theorem profile_equal {A : Sort*} (mk : Package E p (C₀) A) :
    profile E p mk (B.level χ e) = profile E p mk (B.level χ d) := by
  apply same_profile
  · rw [level_active,level_active]
    ext q
    rw [cyclic_active,cyclic_active]
  · intro q h
    rw [B.level_active χ e] at h
    exact congrArg ((MarkedData.levelEquiv p).toMonoidHom.comp ·)
      (B.cyclic_same_loc χ e d (B.cyclic_retained χ e hp good h))

end Pairs
end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.Pairs.marked_field
#print axioms ECPoints.Global.NorthBridge.Pairs.level_field
#print axioms ECPoints.Global.NorthBridge.Pairs.cyclic_active
#print axioms ECPoints.Global.NorthBridge.Pairs.profile_equal
