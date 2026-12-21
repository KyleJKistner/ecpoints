import Bridge.HaarFiniteWildDegree
import Bridge.PowerLocalCyclicImage
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Odd p-primary characters on inertia at p

Every abelian character of exponent dividing p^n is trivial on the
kernel of the cyclotomic character modulo p^(n+1) inside inertia.
The proof uses continuous mod-p characters to control the combined
image, after removing the Frobenius component.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 8500

namespace ECPoints.Conductor.HaarFinite.Wild
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.PowerLocal
open scoped Topology Classical

variable (p : Nat.Primes) (n : ℕ) {G U : Type} [CommGroup G] [Finite G]
  [CommGroup U] [Finite U]
local notation "Γ" => GLoc p
local notation "C" => Multiplicative (ZMod p.val)

theorem image (hp : 3 ≤ p.val) (exp : ∀ a : G, a ^ (p.val^n) = 1)
    (f : (Γ) →* G) (lc : IsLocallyConstant f)
    (ρ : (Γ) →* U) (lr : IsLocallyConstant ρ)
    (t : Γ) (ht : t ∈ inertia p) (u : U) (hu : ρ t = u)
    (gen : ∀ a, a ∈ Subgroup.zpowers u) (div : p.val^n ∣ orderOf u)
    (dvd : p.val ∣ orderOf u)
    (g : Γ) (hi : g ∈ inertia p) (hρ : ρ g = 1) : f g = 1 := by
  let F := normalize p (f.prod ρ)
  have lv : IsLocallyConstant F := normalize_lc p (lc.prodMk lr)
  let r := F.rangeRestrict
  have hs : (r t).val.2 = u := by
    change (normalize p (f.prod ρ) t).2 = u
    rw [normalize_inertia p _ ht]
    exact hu
  let c := CyclicImage.character p u gen dvd
  have hct : (c.comp ρ) t = Multiplicative.ofAdd 1 := by
    rw [MonoidHom.comp_apply,hu]
    exact CyclicImage.character_apply p u gen dvd
  have tests : ∀ χ : F.range →* (C), χ (r t) = 1 → χ = 1 := by
    intro χ hχ
    have hF : r (frob p) = 1 := Subtype.ext (normalize_frob p _)
    have hker : (χ.comp r) (frob p) = 1 := by rw [MonoidHom.comp_apply,hF,map_one]
    apply MonoidHom.ext
    rintro ⟨_,x,rfl⟩
    exact char_one p hp ht (c.comp ρ) (lr.comp c) hct (χ.comp r)
      ((restrict_lc p lv).comp χ) hker hχ x
  have he := CyclicImage.kernel p n exp u gen div F.range (r t) hs tests (r g)
  change (normalize p (f.prod ρ) g).2 = 1 → (normalize p (f.prod ρ) g).1 = 1 at he
  rw [normalize_inertia p _ hi] at he
  exact he hρ

def modPower : GQ →* (ZMod (p.val ^ (n+1)))ˣ :=
  (Units.map (PadicInt.toZModPow (n+1)).toMonoidHom).comp (North.cycl p)

theorem modPower_lc : IsLocallyConstant (modPower p n) := by
  exact (IsLocallyConstant.iff_continuous _).mpr
    ((Units.continuous_map (f := (PadicInt.toZModPow (n+1)).toMonoidHom)
      (North.continuous_toZModPow (n+1))).comp (North.continuous_cycl p))

theorem onto (u : (ZMod (p.val ^ (n+1)))ˣ) :
    ∃ t ∈ inertia p, modPower p n (loc p t) = u := by
  obtain ⟨g,hg,he⟩ := North.cycl_onto_mod p (n+1) u
  exact ⟨g,hg,Units.ext he⟩

theorem kernel (hp : 3 ≤ p.val) (hn : 0 < n)
    (exp : ∀ a : G, a ^ (p.val^n) = 1)
    (f : GQ →* G) (lc : IsLocallyConstant f)
    (g : Γ) (hi : g ∈ inertia p)
    (hg : modPower p n (loc p g) = 1) : f (loc p g) = 1 := by
  have : IsCyclic (ZMod (p.val ^ (n+1)))ˣ :=
    ZMod.isCyclic_units_of_prime_pow p.val p.property (by omega) _
  obtain ⟨u,gen⟩ := IsCyclic.exists_generator (α := (ZMod (p.val ^ (n+1)))ˣ)
  have div : p.val^n ∣ orderOf u := by
    rw [orderOf_eq_card_of_forall_mem_zpowers gen, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ p.property]
    exact dvd_mul_right _ _
  obtain ⟨t,ht,hu⟩ := onto p n u
  exact image p n hp exp (f.comp (loc p)) (lc.comp_continuous (continuous_loc p))
    ((modPower p n).comp (loc p)) ((modPower_lc p n).comp_continuous (continuous_loc p))
    t ht u hu gen div ((dvd_pow_self _ hn.ne').trans div) g hi hg

end ECPoints.Conductor.HaarFinite.Wild

#print axioms ECPoints.Conductor.HaarFinite.Wild.image
#print axioms ECPoints.Conductor.HaarFinite.Wild.kernel
