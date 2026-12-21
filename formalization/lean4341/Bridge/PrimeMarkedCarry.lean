import Bridge.PrimeMarkedValuation

/-!
# Arithmetic carry law at a split rational prime

The valuation formula holds on every fixed element for every locally
constant unramified system of digits. We use the explicit absolute
degree cup with the rational prime and the unramified unit calculation.
No new normalization of the scalar trace enters.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.Marked.Brauer
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp



open Arith.LocalCoh
open Selmer.Reciprocity Selmer.Bar
variable {p q : Nat.Primes}
local notation "G" => GQp q
local notation "U" => (Qpbar q)ˣ
local notation "k" => ZMod p

variable (hpq : p.val ∣ q.val - 1) (e : Embeddings)
variable (ℓ : (GQp q → GQp q → ZMod p) →ₗ[ZMod p] ZMod p)
  (bd : ∀ b, IsLocallyConstant b → ℓ (s1 (Curve.localScalar p q) b) = 0)
  (odd : 2 < p.val)
  (hr : ℓ (fun g h => (reading p q).ψ g * (-kummer e p q h)) = 1)

include hpq bd odd in
lemma square : ℓ (fun g h => (reading p q).ψ g * (reading p q).ψ h) = 0 := by
  let b : G → k := fun g => -((reading p q).ψ g)^2
  have h : IsLocallyConstant b :=
    ((IsLocallyConstant.iff_eventually_eq _).mpr (reading_lc p q)).comp (fun a => -a^2)
  have he : s1 (Curve.localScalar p q) b = (2 : k) • (fun g h => (reading p q).ψ g * (reading p q).ψ h) := by
    funext g j
    change (North.cycl₁ p (North.loc q g)).val * (-((reading p q).ψ j)^2) - (-((reading p q).ψ (g*j))^2) +
      (-((reading p q).ψ g)^2) = 2 * ((reading p q).ψ g * (reading p q).ψ j)
    erw [trivial_cycl hpq g,Units.val_one,(reading p q).add g j]
    ring
  have ne : (2 : k) ≠ 0 := by
    have h2 : ¬p.val ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) odd
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p.val).mp h2
  have hz := bd b h
  erw [he,map_smul,smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left ne

include hpq bd odd hr in
lemma mixed (a m t : k) :
    ℓ (fun g h => (a * (reading p q).ψ g) * (m * (-kummer e p q h) + t * (reading p q).ψ h)) = m * a := by
  have eq : (fun g h => (a * (reading p q).ψ g) * (m * (-kummer e p q h) + t * (reading p q).ψ h)) =
      (m*a) • (fun g h => (reading p q).ψ g * (-kummer e p q h)) + (a*t) • (fun g h => (reading p q).ψ g * (reading p q).ψ h) := by
    funext g h
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [eq,map_add,map_smul,map_smul,hr,square hpq ℓ bd odd,smul_eq_mul,mul_one,smul_zero,add_zero]

lemma digits (n : G → ℕ) (lc : IsLocallyConstant n)
    (add : ∀ g h, n (g*h) = (n g + n h) % p.val)
    (inert : ∀ g ∈ North.inertia q, n g = 0) (g : G) :
    (n g : k) = n (North.frob q) * (reading p q).ψ g := by
  refine proportional (d := fun u => (n u : k)) (lc.comp (fun x => (x : k))) ?_ ?_ g
  · intro u v
    rw [add,ZMod.natCast_mod,Nat.cast_add]
  · intro u hu
    rw [inert u hu,Nat.cast_zero]

include hpq bd odd hr in
theorem carry (a : U) (fixed : ∀ g, action q g a = a)
    (n : G → ℕ) (lc : IsLocallyConstant n)
    (add : ∀ g h, n (g*h) = (n g + n h) % p.val)
    (inert : ∀ g ∈ North.inertia q, n g = 0) :
    value (e q) ℓ (fun g h => a ^ ((n g + n h) / p.val)) =
      (ord q a : k) * n (North.frob q) := by
  obtain ⟨x,hx⟩ := ECPoints.Local.FieldBase.surj_pow (p := p.val) a
  change x ^ p.val = a at hx
  subst a
  obtain ⟨t,ht⟩ := decompose hpq e x fixed
  let w := fun g h => ((n (North.frob q) : k) * (reading p q).ψ g) *
    ((ord q (x ^ p.val) : k) * (-kummer e p q h) + t * (reading p q).ψ h)
  refine Eq.trans (value_eq (e q) ℓ bd (w := w) ?_) (mixed hpq e ℓ bd odd hr _ _ _)
  have carry_eq (g h : G) :
      n g + n h = p.val * ((n g + n h) / p.val) + n (g*h) := by
    rw [add,Nat.div_add_mod]
  rw [← symbol_carry (action q) x n fixed _ carry_eq]
  refine ⟨fun g => (action q g x)^n g,
    ((action_lc x).prodMk lc).comp (fun u => u.1 ^ u.2),fun g h => ?_⟩
  change symbol (action q) x n g h * _ = μ p (e q) (w g h) * _
  rw [show w g h = (n g : k) * ((ord q (x ^ p.val) : k) *
    (-kummer e p q h) + t * (reading p q).ψ h) from by rw [digits n lc add inert g],
    ← mu_pow,symbol,← ht h,mu_fixed hpq]

end ECPoints.Global.Prime.Excision.Marked.Brauer

#print axioms ECPoints.Global.Prime.Excision.Marked.Brauer.square
#print axioms ECPoints.Global.Prime.Excision.Marked.Brauer.carry
