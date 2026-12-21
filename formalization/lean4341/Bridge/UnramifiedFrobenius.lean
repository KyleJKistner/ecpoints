import Bridge.UnramifiedCurve
import OAI.NumberTheory.RankCircuits.XL.North.Current

/-!
# Frobenius in the RankCircuits convention

Pass from the norm criterion for arithmetic Frobenius to the absolute
degree. This supplies the archive's exact density hypothesis for the
chosen `North.frob` and a finite test for zero in unramified cohomology.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6200
namespace ECPoints.Curve
open ECPoints.Local Local.Unramified
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh Modularity.Def
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Module Selmer Primitive ContinuousFibre ResidualRows ArithDual ArithDual.Audit
open scoped Topology ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
local notation "k" => ZMod p

/-- The norm condition in RankCircuits uses arithmetic Frobenius. -/
theorem arithmetic_iff (g : GLoc q) :
    North.Froben q g ↔ absDegree q g = Multiplicative.ofAdd 1 := by
  have e : North.Froben q g ↔ IsGeoFrob g⁻¹ q := by
    constructor
    · intro h x hx
      have ht := h (g⁻¹ x) ((North.norm_gloc g⁻¹ x).le.trans hx)
      have hgi : g (g⁻¹ x) = x := AlgEquiv.apply_symm_apply g x
      erw [hgi,norm_sub_rev] at ht
      exact ht
    · intro h x hx
      have ht := h (g x) ((North.norm_gloc g x).le.trans hx)
      have hig : g⁻¹ (g x) = x := AlgEquiv.symm_apply_apply g x
      erw [hig,norm_sub_rev] at ht
      exact ht
  erw [e, isGeoFrob_abs_iff, map_inv, ofAdd_neg, inv_inj]

def arithmetic_degree (g : GLoc q) (h : North.Froben q g) :
    Degree (North.inertia q) g :=
  ⟨absDegree q, continuous_absDegree q, (ker_absDegree q).trans (local_inertia_eq q).symm,
    (arithmetic_iff q g).mp h⟩

def northDegree : Degree (North.inertia q) (North.frob q) :=
  arithmetic_degree q _ (North.froben_frob q)

theorem north_generates :
    GoodPlace.Generates (𝓝) (North.inertia q) (North.frob q) :=
  (northDegree q).generates

variable {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {μ : Representation (ZMod p) (GLoc q) V}

/-- A representative unramified on inertia is principal precisely when
its Frobenius value lies in `(F-1)Vᴵ`. -/
theorem unramified_zero_iff (lc : IsLocallyConstant μ) (a : placeCycles μ (𝓝))
    (van : ∀ i ∈ North.inertia q, a.val i = 0) :
    (placeBoundaries μ (𝓝)).mkQ a = 0 ↔
      ∃ v : V, (∀ i ∈ North.inertia q, μ i v = v) ∧ μ (North.frob q) v - v = a.val (North.frob q) := by
  let c : Unramified.cycles μ (North.inertia q) := ⟨a,van⟩
  have e : (placeBoundaries μ (𝓝)).mkQ a = 0 ↔ project μ (North.inertia q) c = 0 :=
    ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  rw [e,project_zero_iff lc]
  constructor
  · rintro ⟨v,h⟩
    exact ⟨v.val,(mem_fixed _).mp v.property,
      congrArg (fun t : Unramified.cycles μ (North.inertia q) => t.val.val (North.frob q)) h⟩
  · rintro ⟨v,hv,h⟩
    exact ⟨⟨v,(mem_fixed _).mpr hv⟩, evaluate_injective (northDegree q) μ (Subtype.ext h)⟩


/-- Absolute invariance is tested on inertia and a single chosen Frobenius. -/
theorem fixed_north (lc : IsLocallyConstant μ) (v : V) :
    v ∈ μ.invariants ↔ (∀ i ∈ North.inertia q, μ i v = v) ∧ μ (North.frob q) v = v := by
  constructor
  · intro h
    have hv := (Representation.mem_invariants μ _).mp h
    exact ⟨fun i _ => hv i, hv _⟩
  · rintro ⟨hi,hF⟩
    let w : fixed μ (North.inertia q) := ⟨v,(mem_fixed v).mpr hi⟩
    exact (mem_ker_difference (northDegree q) lc w).mp
      (LinearMap.mem_ker.mpr (Subtype.ext (sub_eq_zero.mpr hF)))

theorem fixed_north_unramified (lc : IsLocallyConstant μ)
    (inert : ∀ i ∈ North.inertia q, μ i = 1) :
    μ.invariants = LinearMap.ker (μ (North.frob q) - 1) := by
  ext v
  rw [fixed_north p q lc,LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,
    sub_eq_zero,and_iff_right]
  intro i hi
  rw [inert i hi,Module.End.one_apply]

/-- The local elliptic-curve unramified group presented by the RankCircuits
Frobenius difference on the inertia-fixed module. -/
def unramified_quotient :
    (fixed (localRep E p q) (North.inertia q) ⧸
      LinearMap.range (difference (northDegree q) (localRep E p q))) ≃ₗ[k]
        unramifiedAt E p q :=
  (quotientEquiv (northDegree q) (local_constant E p q)).trans
    (LinearEquiv.ofEq _ _ (by rw [local_inertia_eq]; rfl))

theorem unramified_fixed_frob
    (inert : ∀ i ∈ North.inertia q, localRep E p q i = 1) :
    finrank k (unramifiedAt E p q) =
      finrank k (LinearMap.ker (localRep E p q (North.frob q) - 1)) := by
  rw [unramified_fixed,fixed_north_unramified p q (local_constant E p q) inert]

/-- At a fully split place the unramified dimension is two. -/
theorem unramified_split (b : Coordinates p)
    (inert : ∀ i ∈ North.inertia q, localRep E p q i = 1)
    (split : localRep E p q (North.frob q) = 1) :
    finrank k (unramifiedAt E p q) = 2 := by
  rw [unramified_fixed_frob E p q inert,split,sub_self,LinearMap.ker_zero,finrank_top,
    b.finrank_eq,finrank_prod,Module.finrank_self]

/-- The local unramified subgroup vanishes if Frobenius has no fixed vectors,
even when the coefficient action is ramified. -/
theorem unramified_silent
    (silent : ∀ v, localRep E p q (North.frob q) v = v → v = 0) :
    unramifiedAt E p q = ⊥ := by
  have := finite_at E p q
  have h : Representation.invariants (localRep E p q) = ⊥ :=
    eq_bot_iff.mpr fun v hv => (Submodule.mem_bot _).mpr (silent v
      ((Representation.mem_invariants _ v).mp hv _))
  refine (Submodule.eq_of_le_of_finrank_le bot_le ?_).symm
  rw [unramified_fixed,h,finrank_bot,finrank_bot]

#print axioms arithmetic_iff
#print axioms northDegree
#print axioms north_generates
#print axioms unramified_zero_iff
#print axioms fixed_north
#print axioms fixed_north_unramified
#print axioms unramified_quotient
#print axioms unramified_fixed_frob
#print axioms unramified_split
#print axioms unramified_silent
end ECPoints.Curve
