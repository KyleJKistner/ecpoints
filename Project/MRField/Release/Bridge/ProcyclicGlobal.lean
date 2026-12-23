import MRField.Release.Bridge.ProcyclicCorrection
import MRField.Release.Bridge.ProcyclicEmbeddings
import MRField.Release.Bridge.KummerCases
import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc

/-!
# Scalar localization for the quotient unramified outside S

We combine absolute detection with an unramified primitive at every
omitted place, conjugacy on the retained ones, and correction followed
by descent. The result is in the exact cochain and quotient forms of
Selmer.Primitive and Selmer.ScalarRealization.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
namespace ECPoints.Global.Procyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Function Filter Selmer Selmer.Bar Selmer.Primitive Selmer.ScalarRealization
open scoped Topology

variable {K : IntermediateField ℚ ℂ} [NumberField K] (S : Set (FinPlace K))
  {p : ℕ}

local notation "π" => QuotientGroup.mk' (ramKernel S)

section Places

/-- One selected local embedding for every retained place. -/
def places : Primitive.Places S (GKS S) (𝓝) where
  D v := localGal K (pointAt v.val)
  grp _ := inferInstance
  loc v := quotientLoc S (pointAt v.val)
  M _ := 𝓝
  cont v _ := (continuous_quotientLoc S (pointAt v.val)).continuousAt

/-- A covering family only needs a comparison from the selected
decomposition groups. Additional sites are allowed. -/
def Covers {J : Type} (P : Primitive.Places J (GKS S) (𝓝)) : Prop :=
  ∀ v : S, ∃ (j : J) (u : (places S).D v →* P.D j),
    (∀ g, Tendsto u ((places S).M v g) (P.M j (u g))) ∧
      ∀ g, P.loc j (u g) = (places S).loc v g

theorem covers_places : Covers S (places S) :=
  fun v => ⟨v,MonoidHom.id _,fun _ => tendsto_id,fun _ => rfl⟩

theorem injective_of_cover {J k : Type} [CommRing k] {ξ : GKS S →* k}
    {P : Primitive.Places J (GKS S) (𝓝)} (cover : Covers S P)
    (inj : InjectiveH₂ (places S) ξ) : InjectiveH₂ P ξ := by
  intro z hc hd hloc
  apply inj z hc hd
  intro v
  obtain ⟨j,u,hu,e⟩ := cover v
  obtain ⟨b,hb,db⟩ := hloc j
  refine ⟨b ∘ u,fun g => (hu g).eventually (hb _),?_⟩
  funext g h
  simpa only [d₁,MonoidHom.comp_apply,Function.comp_apply,map_mul,e] using
    congrFun (congrFun db (u g)) (u h)

end Places


section General
variable [Fact p.Prime] {χ : GKS S →* ZMod p} {z : GKS S → GKS S → ZMod p}

/-- Vanishing for the chosen local sites suffices for every finite
embedding after inflation. -/
theorem finite_splits (act : LC₁ (𝓝) χ) (lc : LC₂ (𝓝) z) (closed : s2 χ z = 0)
    (loc : ∀ v : S, ∃ b : (places S).D v → ZMod p, LC₁ ((places S).M v) b ∧
      d₁ (χ.comp ((places S).loc v)) b =
        fun g h => z ((places S).loc v g) ((places S).loc v h)) :
    FiniteSplits (χ.comp π) (fun g h => z (π g) (π h)) := by
  intro ℓ hℓ ι
  by_cases hv : finPlace K ι ∈ S
  · exact (scalar_cycle act lc closed).from_pointAt π QuotientGroup.continuous_mk ι
      (loc ⟨_,hv⟩)
  · obtain ⟨b,hb,db,_⟩ := scalar_primitive S ι act lc closed hv
    exact ⟨b,hb,db⟩

/-- The cochain-level localization theorem, with one arithmetic correction
assumption and no local hypothesis outside S. -/
theorem injective_of_correction (odd : 2 < p) (act : LC₁ (𝓝) χ)
    (fix : Correction S (χ.comp π)) : InjectiveH₂ (places S) χ := by
  intro w lc closed loc
  have C := (scalar_cycle act lc closed).pull π QuotientGroup.continuous_mk
  have hψ : LC₁ (𝓝) (χ.comp π) :=
    fun g => (QuotientGroup.continuous_mk (N := ramKernel S)).continuousAt (act (π g))
  obtain ⟨b,hb,db⟩ := absolute_scalar odd hψ C.lc C.cocycle
    (finite_splits S act lc closed loc)
  exact correct_and_descend S fix act lc closed hb db

/-- In the exact shape of the archive's scalar localization. -/
theorem localization_of_correction {J : Type} (odd : 2 < p)
    (fix : Correction S (χ.comp π)) {P : Primitive.Places J (GKS S) (𝓝)}
    (cover : Covers S P) (T : Conditions χ (𝓝))
    (U : ∀ j, Conditions (χ.comp (P.loc j)) (P.M j)) :
    Injective (LinearMap.pi fun j => ScalarRealization.res (P.loc j) T (U j) (P.cont j)) :=
  (ScalarRealization.injective_iff P T U).mpr
    (injective_of_cover S cover (injective_of_correction S odd T.lc fix))

end General


section Tate
variable (p)

/-- The Tate character kills the closed normal closure of omitted inertia.
This part applies to a general modulus. -/
theorem ramKernel_tate (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p) :
    ramKernel S ≤ (tateLine K p).ker := by
  have hc := ((IsLocallyConstant.iff_eventually_eq _).mpr (lc_tateLine K p)).isClosed_fiber 1
  apply ramKernel_le_normal S hc
  rintro v hv _ ⟨i,hi,rfl⟩
  change (modCyc p (resQ (pointAt v) i.val)).val = 1
  exact congrArg Units.val (modCyc_inertia (pointAt v) hi (away v hv))

/-- The actual Tate line on the maximal quotient unramified outside S. -/
def quotientTate (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p) : GKS S →* ZMod p :=
  QuotientGroup.lift (ramKernel S) (tateLine K p) (ramKernel_tate S p away)

variable {p} (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)

@[simp] theorem quotientTate_comp :
    (quotientTate S p away).comp π = tateLine K p := rfl

theorem quotientTate_local {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) :
    (quotientTate S p away).comp (quotientLoc S ι) = (tateLine K p).comp (resK K ι) :=
  rfl

theorem quotientTate_lc : LC₁ (𝓝) (quotientTate S p away) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mp
  intro U
  rw [← (QuotientGroup.isQuotientMap_mk (ramKernel S)).isOpen_preimage]
  exact ((IsLocallyConstant.iff_eventually_eq _).mpr (lc_tateLine K p)) U

variable [Fact p.Prime]

theorem quotientConditions : Conditions (quotientTate S p away) (𝓝) :=
  ⟨mul_nhds,quotientTate_lc S away⟩

theorem localConditions (v : S) :
    Conditions ((quotientTate S p away).comp ((places S).loc v)) ((places S).M v) := by
  change Conditions ((tateLine K p).comp (resK K (pointAt v.val))) (𝓝)
  exact ⟨mul_nhds, fun g =>
    (continuous_resK K (pointAt v.val)).continuousAt (lc_tateLine K p _)⟩

/-- The localization map on the actual continuous scalar H² quotients. -/
def tateLocalization :=
  ScalarRealization.localization (places S) (quotientConditions S away) (localConditions S away)

theorem tate_injective (odd : 2 < p) (fix : Correction S (tateLine K p)) :
    InjectiveH₂ (places S) (quotientTate S p away) :=
  injective_of_correction S odd (quotientTate_lc S away) fix

theorem tate_localization (odd : 2 < p) (fix : Correction S (tateLine K p)) :
    Injective (tateLocalization S away) :=
  (ScalarRealization.injective_iff _ _ _).mpr (tate_injective S away odd fix)

end Tate


section Cases
variable [Fact p.Prime] {s : Set Nat.Primes} (odd : 2 < p)
  (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)

include odd

/-- Clearing a power prime to p is sufficient. -/
theorem injective_pow {n : ℕ} (clears : Idele.clearsPow (Arith.places K s) n) (hn : ¬p ∣ n)
    (larger : ∀ v ∉ S, FinPlace.resPrime v ∉ s) :
    InjectiveH₂ (places S) (quotientTate S p away) :=
  tate_injective S away odd (Kummer.correction_pow clears hn larger away)

theorem localization_pow {n : ℕ} (clears : Idele.clearsPow (Arith.places K s) n) (hn : ¬p ∣ n)
    (larger : ∀ v ∉ S, FinPlace.resPrime v ∉ s) :
    Injective (tateLocalization S away) :=
  tate_localization S away odd (Kummer.correction_pow clears hn larger away)

theorem injective_clears (clears : Idele.Clears K s)
    (larger : ∀ v ∉ S, FinPlace.resPrime v ∉ s) :
    InjectiveH₂ (places S) (quotientTate S p away) :=
  tate_injective S away odd (Kummer.correction clears larger away)

theorem localization_clears (clears : Idele.Clears K s)
    (larger : ∀ v ∉ S, FinPlace.resPrime v ∉ s) :
    Injective (tateLocalization S away) :=
  tate_localization S away odd (Kummer.correction clears larger away)

theorem injective_classNumber (hn : ¬p ∣ NumberField.classNumber K) :
    InjectiveH₂ (places S) (quotientTate S p away) :=
  tate_injective S away odd (Kummer.correction_classNumber hn away)

theorem localization_classNumber (hn : ¬p ∣ NumberField.classNumber K) :
    Injective (tateLocalization S away) :=
  tate_localization S away odd (Kummer.correction_classNumber hn away)

variable (T : Set (FinPlace (⊥ : IntermediateField ℚ ℂ)))
  (ht : ∀ v ∉ T, ¬(FinPlace.resPrime v).val ∣ p)

/-- Over the rational field the support need only contain the place above p. -/
theorem injective_bot : InjectiveH₂ (places T) (quotientTate T p ht) :=
  tate_injective T ht odd (Kummer.correction_bot ht)

/-- Injectivity of the archive's actual scalar localization map over ℚ. -/
theorem localization_bot : Injective (tateLocalization T ht) :=
  tate_localization T ht odd (Kummer.correction_bot ht)

end Cases
end ECPoints.Global.Procyclic
#print axioms ECPoints.Global.Procyclic.finite_splits
#print axioms ECPoints.Global.Procyclic.injective_of_correction
#print axioms ECPoints.Global.Procyclic.localization_of_correction
#print axioms ECPoints.Global.Procyclic.localization_pow
#print axioms ECPoints.Global.Procyclic.localization_clears
#print axioms ECPoints.Global.Procyclic.localization_classNumber
#print axioms ECPoints.Global.Procyclic.injective_bot
#print axioms ECPoints.Global.Procyclic.localization_bot
