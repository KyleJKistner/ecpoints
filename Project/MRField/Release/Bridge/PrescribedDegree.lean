import MRField.Release.Bridge.KummerApprox
import OAI.NumberTheory.Transcendence.Arith.Local.Degree

/-!
# A cyclic test with prescribed local degree characters

First work over a field K containing the p-th roots of unity. Prescribe
the restrictions of the unramified characters of a smaller field F.
The comparison holds at every embedding above the selected places.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4800
namespace ECPoints.Global.DegreeTest
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Selmer.Primitive Filter Topology Multiplicative

variable {F K : IntermediateField ℚ ℂ} [NumberField F] [NumberField K]
  {p : ℕ} [NeZero p] {ℓ : ℕ} [Fact ℓ.Prime]

def degree (p : ℕ) [NeZero p] (h : GK K ≤ GK F) (ι : qbar →+* Qpbar ℓ) :
    localGal K ι →* Multiplicative (ZMod p) :=
  (localDegreeMod F ι p).comp (Subgroup.inclusion (local_le h ι))

omit [NumberField K] in
theorem lc_degree (h : GK K ≤ GK F) (ι : qbar →+* Qpbar ℓ) :
    LC₁ (𝓝) (degree p h ι) := by
  have hc : Continuous (degree p h ι) :=
    (continuous_localDegreeMod F ι p).comp (continuous_subtype_val.subtype_mk _)
  exact (IsLocallyConstant.iff_eventually_eq _).mp
    ((IsLocallyConstant.iff_continuous _).mpr hc)

omit [NumberField K] in
theorem degree_eq (p : ℕ) [NeZero p] (h : GK K ≤ GK F)
    {ι κ : qbar →+* Qpbar ℓ} (same : SamePlace F ι κ)
    {g : localGal K ι} {u : localGal K κ}
    (he : absDegree ℓ g.val = absDegree ℓ u.val) :
    degree p h ι g = degree p h κ u := by
  have e : resDeg F ι = resDeg F κ := by
    rw [resDeg_eq_f,resDeg_eq_f,(finPlace_eq_iff ..).mpr same]
  have eq : localDegree F ι (Subgroup.inclusion (local_le h ι) g) =
      localDegree F κ (Subgroup.inclusion (local_le h κ) u) := by
    rw [← pow_left_inj (resDeg_pos F ι).ne',localDegree_pow,e,localDegree_pow]
    exact he
  exact congrArg (fun z : Multiplicative ZHat => ofAdd (ZHat.mod p z.toAdd)) eq

variable (h : GK K ≤ GK F) (y : GK K →* Multiplicative (ZMod p))

omit [NumberField K] in
theorem same_place {ι κ : qbar →+* Qpbar ℓ} (same : SamePlace K ι κ)
    (e : ∀ g, y (resK K ι g) = degree p h ι g) :
    ∀ g, y (resK K κ g) = degree p h κ g := by
  obtain ⟨τ,σ,rfl⟩ := samePlace_iff_orbit.mp same
  intro g
  have hmem := (mem_localGal_post K _ τ g.val).mp g.property
  rw [localGal_pre] at hmem
  let u : localGal K ι := ⟨τ⁻¹ * g.val * τ,hmem⟩
  have he : resK K _ g = σ⁻¹ * resK K ι u * σ := by
    apply Subtype.ext
    rw [coe_resK,resQ_post,resQ_pre]
    rfl
  rw [he,map_mul,map_mul,map_inv,mul_comm _ (y σ),← mul_assoc,mul_inv_cancel,one_mul,e]
  refine degree_eq p h (same.of_le ((GK_le_iff ..).mp h)) ?_
  change absDegree ℓ (τ⁻¹*g.val*τ) = absDegree ℓ g.val
  rw [map_mul,map_mul,map_inv,mul_comm _ (absDegree ℓ τ),← mul_assoc,mul_inv_cancel,one_mul]

theorem all_embeddings {q : ℕ} [Fact q.Prime] {ι : qbar →+* Qpbar ℓ}
    {κ : qbar →+* Qpbar q} (eq : finPlace K ι = finPlace K κ)
    (e : ∀ g, y (resK K ι g) = degree p h ι g) :
    ∀ g, y (resK K κ g) = degree p h κ g := by
  have he : q = ℓ := by
    rw [← resPrime_finPlace K κ,← eq,resPrime_finPlace]
  subst q
  exact same_place h y ((finPlace_eq_iff ..).mp eq) e

/-- Every finite collection of rational primes can be handled at once,
including p and the primes of bad reduction. -/
theorem prescribe (fix : ∀ g, tateLine K p g = 1)
    {R : Set Nat.Primes} (hr : R.Finite) :
    ∃ y : GK K →* Multiplicative (ZMod p), LC₁ (𝓝) y ∧
      ∀ (q : ℕ) [hq : Fact q.Prime], (⟨q,hq.out⟩ : Nat.Primes) ∈ R →
        ∀ (ι : qbar →+* Qpbar q) (g : localGal K ι), y (resK K ι g) = degree p h ι g := by
  let S : Set (FinPlace K) := {v | v.resPrime ∈ R}
  have hs : S.Finite := (places_finite (K := K) hr).preimage
    (f := Place.fin) (fun _ _ _ _ e => Place.fin.inj e)
  obtain ⟨t,ht,e⟩ := Kummer.prescribe fix hs
    (fun v => degree p h (pointAt v.val)) (fun _ => lc_degree h _)
  refine ⟨t,ht,fun q _ hq ι => ?_⟩
  have hv : finPlace K ι ∈ S := by
    change (finPlace K ι).resPrime ∈ R
    rwa [show (finPlace K ι).resPrime = (⟨q,Fact.out⟩ : Nat.Primes) from
      Subtype.ext (resPrime_finPlace K ι)]
  exact all_embeddings h t (finPlace_pointAt (finPlace K ι)) (e ⟨_,hv⟩)

end ECPoints.Global.DegreeTest

#print axioms ECPoints.Global.DegreeTest.prescribe
