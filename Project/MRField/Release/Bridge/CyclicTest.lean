import MRField.Release.Bridge.PrescribedDegree
import MRField.Release.Bridge.CharacterTransfer

/-!
# A single global character with full local degree at each test place

For any number field and any finite set of places we construct a cyclic
quotient of odd prime order. Its local characters on the chosen places
are precisely unramified degree modulo p. Additional ramification away
from the set is allowed. This avoids a descent of a hyperplane of local
invariants from the cyclotomic extension.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

namespace ECPoints.Global.DegreeTest
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Selmer.Primitive Filter Topology Multiplicative

variable {F K : IntermediateField ℚ ℂ} [NumberField F] [NumberField K]
  {p : ℕ} [Fact p.Prime] {ℓ : ℕ} [Fact ℓ.Prime]

theorem pow_injective {n : ℕ} (hn : ¬p ∣ n) :
    Function.Injective (fun t : Multiplicative (ZMod p) => t^n) := by
  intro a b h
  have e := congrArg toAdd h
  simp only [toAdd_pow,nsmul_eq_mul] at e
  have ne : (n : ZMod p) ≠ 0 := fun hh => hn ((ZMod.natCast_eq_zero_iff _ _).mp hh)
  exact toAdd.injective (mul_left_cancel₀ ne e)

variable (ψ : GK F →* ZMod p)
  (eq : GK K = (splitMap ψ).ker.map (GK F).subtype)
  (y : GK K →* Multiplicative (ZMod p)) (z : GK F →* Multiplicative (ZMod p))

omit [NumberField K] in
theorem transferred (norm : CommonValues (splitMap ψ).ker (y.comp (Split.toField ψ eq)) z)
    (deg : ∀ (κ : qbar →+* Qpbar ℓ) (u : localGal K κ),
      y (resK K κ u) = degree p (Split.le ψ eq) κ u)
    (ι : qbar →+* Qpbar ℓ) (g : localGal F ι)
    (hg : resK F ι g ∈ (splitMap ψ).ker) :
    z (resK F ι g) = localDegreeMod F ι p g := by
  let t := Split.toField ψ eq
  let j : localGal K ι := ⟨g.val,(t ⟨_,hg⟩).property⟩
  refine norm _ hg _ ?_
  intro σ x hx
  let κ := ι.comp σ.val.toRingHom
  have hi : resQ κ g.val = (t x).val := by
    rw [resQ_pre]
    exact congrArg Subtype.val hx.symm
  let u : localGal K κ := ⟨g.val,(mem_localGal K κ).mpr (hi.symm ▸ (t x).property)⟩
  change y (t x) = degree p (Split.le ψ eq) ι j
  rw [show t x = resK K κ u from Subtype.ext hi.symm,deg]
  exact degree_eq p _ (samePlace_pre ι σ).symm rfl

theorem prescribe_global (F : IntermediateField ℚ ℂ) [NumberField F] (odd : 2 < p)
    {R : Set Nat.Primes} (hr : R.Finite) :
    ∃ z : GK F →* Multiplicative (ZMod p), LC₁ (𝓝) z ∧
      ∀ (q : ℕ) [hq : Fact q.Prime], (⟨q,hq.out⟩ : Nat.Primes) ∈ R →
        ∀ (ι : qbar →+* Qpbar q), z.comp (resK F ι) = localDegreeMod F ι p := by
  let ψ := tateLine F p
  have hψ := lc_tateLine F p
  obtain ⟨L,hL,eq⟩ := split_field ψ hψ
  have fix : ∀ g, tateLine L p g = 1 := Split.coeff ψ eq
  obtain ⟨t,ht,he⟩ := prescribe (Split.le ψ eq) fix hr
  let i := Split.toField ψ eq
  have hi := Split.continuous_toField ψ eq
  have ht' : LC₁ (𝓝) (t.comp i) :=
    fun g => (hi.tendsto g).eventually (ht (i g))
  obtain ⟨u,hu,hc⟩ := transfer_char (splitMap ψ) (split_lc ψ hψ) (split_order odd)
    (t.comp i) ht'
  refine ⟨u,hu,fun q _ hq ι => MonoidHom.ext fun g => ?_⟩
  apply pow_injective (split_order odd)
  change u (resK F ι g) ^ Nat.card (SplitGroup p) = localDegreeMod F ι p g ^ _
  rw [← map_pow,← map_pow,← map_pow]
  refine transferred ψ eq t u hc (he q hq) ι _ ?_
  rw [MonoidHom.mem_ker,map_pow,map_pow]
  exact pow_card_eq_one'

theorem exists_test (odd : 2 < p) {S : Set (FinPlace F)} (hs : S.Finite) :
    ∃ z : GK F →* Multiplicative (ZMod p), LC₁ (𝓝) z ∧ Function.Surjective z ∧
      ∀ (q : ℕ) [Fact q.Prime] (ι : qbar →+* Qpbar q), finPlace F ι ∈ S →
        z.comp (resK F ι) = localDegreeMod F ι p := by
  let r : Nat.Primes := ⟨p,Fact.out⟩
  obtain ⟨u,hu,h⟩ := prescribe_global F odd ((hs.image FinPlace.resPrime).insert r)
  refine ⟨u,hu,?_,fun q _ ι hι => h q (Set.mem_insert_of_mem _ ?_) ι⟩
  · let j := LocalCoh.Base.ι p
    intro x
    obtain ⟨g,hg⟩ := localDegreeMod_surjective F j p x
    rw [← h p (Set.mem_insert _ _) j] at hg
    exact ⟨resK F j g,hg⟩
  · exact ⟨finPlace F ι,hι,Subtype.ext (resPrime_finPlace F ι)⟩

theorem exists_nonzero (odd : 2 < p) {S : Set (FinPlace F)} (hs : S.Finite) :
    ∃ z : GK F →* Multiplicative (ZMod p), LC₁ (𝓝) z ∧ Function.Surjective z ∧
      ∀ (q : ℕ) [Fact q.Prime] (ι : qbar →+* Qpbar q), finPlace F ι ∈ S →
        z.comp (resK F ι) ≠ 1 := by
  obtain ⟨u,hu,sur,h⟩ := exists_test odd hs
  refine ⟨u,hu,sur,fun q _ ι hι he => ?_⟩
  obtain ⟨g,hg⟩ := localDegreeMod_surjective F ι p (ofAdd 1)
  rw [← h q ι hι,he] at hg
  exact (zero_ne_one : (0 : ZMod p) ≠ 1) (congrArg (@Multiplicative.toAdd (ZMod p)) hg)

end ECPoints.Global.DegreeTest

#print axioms ECPoints.Global.DegreeTest.exists_test
#print axioms ECPoints.Global.DegreeTest.exists_nonzero
