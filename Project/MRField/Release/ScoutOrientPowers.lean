import MRField.Release.ScoutOrientPoint

/-!
# Only a cyclic restriction of each row function matters

The full joint quotient can be ramified. It suffices that this coordinate
be unchanged on right inertia cosets and be additive on powers of the
one chosen geometric Frobenius. No condition at unrelated elements is used.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 6800
namespace MRScout.Orient
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CFT
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.LocalCyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Function Filter Topology
open Multiplicative
open scoped Classical
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] {p ℓ : ℕ}
    [Fact p.Prime] [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "G" => localGal K ι
local notation "π" => resK K ι
local notation "R" => resCard K ι
local notation "Q" => Qpbar ℓ
local notation "V" => finPlace K ι
local notation "χ" => MonoidHom.comp (tateLine K p) (resK K ι)
local notation "C" => completionConditions (K := K) (p := p) ι
variable {n j : ℕ} [NeZero n]

variable {ι} {D : Type*} [Group D] {ρ : localGal K ι →* D}
    {t : localGal K ι} {f : D → ZMod p}

theorem representatives (ht : IsGeoFrob t.val R) (l : LC₁ (𝓝) ρ) (g : G) :
    ∃ (a : ℕ) (v : G), v.val ∈ Arith.Local.inertia ℓ ∧ ρ g = ρ (t^a * v) := by
  have op := ((IsLocallyConstant.iff_eventually_eq _).mpr l).isOpen_fiber (ρ g)
  obtain ⟨_,⟨a,v,hv,rfl⟩,eq⟩ := (dense_localGal ht).exists_mem_open op ⟨g,rfl⟩
  exact ⟨a,v,hv,Eq.symm eq⟩

def OnInertia (ρ : G →* D) (f : D → ZMod p) : Prop :=
  ∀ g v : G, v.val ∈ Arith.Local.inertia ℓ → f (ρ (g*v)) = f (ρ g)

def OnPowers (f : D → ZMod p) (x : D) : Prop :=
  ∀ a b : ℕ, f (x^(a+b)) = f (x^a) + f (x^b)

theorem on_powers (ht : IsGeoFrob t.val R) (l : LC₁ (𝓝) ρ)
    (hi : OnInertia ρ f) (ha : OnPowers f (ρ t)) (g h : G) :
    f (ρ (g*h)) = f (ρ g) + f (ρ h) := by
  obtain ⟨a,v,hv,eg⟩ := representatives ht l g
  obtain ⟨b,w,hw,eh⟩ := representatives ht l h
  have hc : ((t^b)⁻¹ * v * t^b : G).val ∈ Arith.Local.inertia ℓ :=
    Subgroup.Normal.conj_mem' (inferInstance : (Arith.Local.inertia ℓ).Normal) _ hv (t^b).val
  have eq : t^a * v * (t^b * w) = t^(a+b) * ((t^b)⁻¹ * v * t^b) * w := by
    rw [pow_add]
    group
  rw [map_mul,eg,eh,← map_mul,eq,hi _ w hw,hi _ _ hc,hi _ _ hv,hi _ _ hw,
    map_pow,map_pow,map_pow,ha]

variable (s : Single K p n ι)

omit [NeZero n] in
include s in
theorem restricted (ht : IsGeoFrob t.val R) (l : LC₁ (𝓝) ρ)
    (hi : OnInertia ρ f) (ha : OnPowers f (ρ t)) :
    LC₁ (𝓝) (f ∘ ρ) ∧ s1 χ (f ∘ ρ) = 0 ∧
    (∀ g : G, g.val ∈ Arith.Local.inertia ℓ → f (ρ g) = 0) := by
  have hq : p*((n/p)*s.quotient)+1 = R := by
    rw [← mul_assoc,Nat.mul_div_cancel' s.multiple,s.cardinal]
  have add := on_powers ht l hi ha
  refine ⟨fun g => (l g).mono (fun _ h => congrArg f h),?_,?_⟩
  · funext g h
    rw [s1,MonoidHom.comp_apply,Mark.fixed ι s.prime_to hq,one_mul,
      Function.comp_apply,Function.comp_apply,Function.comp_apply,add,Pi.zero_apply,Pi.zero_apply]
    abel
  · intro g hg
    have e := hi 1 g hg
    rw [add] at e
    exact add_left_cancel (e.trans (add_zero _).symm)

end MRScout.Orient
#print axioms MRScout.Orient.representatives
#print axioms MRScout.Orient.on_powers
#print axioms MRScout.Orient.restricted

