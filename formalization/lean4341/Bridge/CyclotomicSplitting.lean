import Bridge.CyclotomicTest

/-!
# Splitting every supported absolute scalar class in a common layer

A number field need not contain the p-th roots of unity. A single
cyclotomic extension, depending only on the support and the ground
field, kills every absolute class supported at the specified places.
If these include the places over p, the extension lies inside the
allowed tower. The local tests use arbitrary finite embeddings.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
namespace ECPoints.Global.Cyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Procyclic LocalCyclic Selmer Selmer.Bar Selmer.Primitive Selmer.ScalarRealization
open Filter Topology Function
open scoped Classical
variable {F : IntermediateField ℚ ℂ} [NumberField F] {p : ℕ} [Fact p.Prime]
  {S : Set (FinPlace F)}
local notation "k" => ZMod p

variable {K : IntermediateField ℚ ℂ}

variable (F p) in
omit [Fact p.Prime] in
lemma cyclotomic_field (n : ℕ) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧
      GK K = GK F ⊓ (modCyc (p^(n+1))).ker := by
  apply exists_GK_eq
  exact (isOpen_GK F).inter ((isLocallyConstant_modCyc _).isOpen_fiber 1)

omit [Fact p.Prime] in
lemma cyclotomic_unramified (away : ∀ v ∉ S, ¬ v.resPrime.val ∣ p) {n : ℕ}
    (eq : GK K = GK F ⊓ (modCyc (p^(n+1))).ker) :
    ramKernel S ≤ GKrel F K := by
  apply ramKernel_le S isClosed_GKrel
  intro ℓ hl ι hv
  rintro _ ⟨g,hg,rfl⟩
  change (resK F ι g).val ∈ GK K
  rw [eq]
  refine ⟨(resK F ι g).property,?_⟩
  have hn := away (finPlace F ι) hv
  rw [resPrime_finPlace] at hn
  exact modCyc_inertia ι (show g.val ∈ inertia ℓ from hg)
    (fun h => hn ((Fact.out : ℓ.Prime).dvd_of_dvd_pow h))

lemma cyclotomic_fixed {n : ℕ} (sub : GK K ≤ (modCyc (p^(n+1))).ker) :
    ∀ g, tateLine K p g = 1 :=
  fun g => congrArg Units.val ((modCyc p).mem_ker.mp
    (ker_modCyc_le (dvd_pow_self _ (Nat.succ_ne_zero _)) (sub g.property)))

variable (z : cycles (tateLine F p) (𝓝))

omit [NumberField F] in
lemma local_pull {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
    (hFK : F ≤ K) (h : SolvableAt z.val ι) :
    SolvableAt (fun g j => z.val (Subgroup.inclusion (GK_antitone hFK) g)
      (Subgroup.inclusion (GK_antitone hFK) j)) ι := by
  let u := Subgroup.inclusion (localGal_antitone ι hFK)
  have cu : Continuous u := continuous_subtype_val.subtype_mk _
  obtain ⟨b,hb,db⟩ := h
  refine ⟨b ∘ u,fun g => cu.continuousAt (hb (u g)),?_⟩
  funext g j
  have e := congrFun (congrFun db (u g)) (u j)
  rw [s1,← map_mul] at e
  exact e

lemma local_splitting {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
    (hFK : F ≤ K) {n : ℕ} (sub : GK K ≤ (modCyc (p^(n+1))).ker)
    (hn : sampleBound F p ℓ < p^(n+1)) :
    SolvableAt (fun g j => z.val (Subgroup.inclusion (GK_antitone hFK) g)
      (Subgroup.inclusion (GK_antitone hFK) j)) ι := by
  obtain ⟨d,hd,ne,hker⟩ := local_test ι hn
  let u := Subgroup.inclusion (localGal_antitone ι hFK)
  have hu (g : localGal K ι) : u g ∈ d.ker := hker (sub (resK K ι g).property)
  let j := u.codRestrict d.ker hu
  have cu : Continuous u := continuous_subtype_val.subtype_mk _
  have cj : Continuous j := cu.subtype_mk _
  obtain ⟨lc,cl⟩ := mem_cycles.mp z.property
  have C := (scalar_cycle (lc_tateLine F p) lc cl).pull (resK F ι) (continuous_resK F ι)
  obtain ⟨b,hb,db⟩ := LocalCyclic.restrict_kernel ι d hd ne C.lc C.cocycle
  refine ⟨b ∘ j,fun g => cj.continuousAt (hb (j g)),?_⟩
  funext g h
  have e := congrFun (congrFun db (j g)) (j h)
  rw [s1,← map_mul] at e
  exact e

theorem split_in_layer [NumberField K] (odd : 2 < p)
    (hu : Supported S ((absoluteConditions F p).cls z))
    (hFK : F ≤ K) {n : ℕ} (sub : GK K ≤ (modCyc (p^(n+1))).ker)
    (hn : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ),
      finPlace F ι ∈ S → sampleBound F p ℓ < p^(n+1)) :
    ∃ b : GK K → k, LC₁ (𝓝) b ∧
      s1 (tateLine K p) b = fun g h => z.val (Subgroup.inclusion (GK_antitone hFK) g)
        (Subgroup.inclusion (GK_antitone hFK) h) := by
  let u := Subgroup.inclusion (GK_antitone hFK)
  have cu : Continuous u := continuous_subtype_val.subtype_mk _
  obtain ⟨lc,cl⟩ := mem_cycles.mp z.property
  have C := (scalar_cycle (lc_tateLine F p) lc cl).pull u cu
  refine absolute_scalar odd (lc_tateLine K p) C.lc C.cocycle ?_
  intro ℓ hl ι
  by_cases hv : finPlace F ι ∈ S
  · exact local_splitting z ι hFK sub (hn _ ι hv)
  · exact local_pull z ι hFK ((restrict_zero ι z).mp (hu _ ι hv))

theorem common_layer (odd : 2 < p) (hs : S.Finite)
    (away : ∀ v ∉ S, ¬ v.resPrime.val ∣ p) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ ∃ hFK : F ≤ K,
      ramKernel S ≤ GKrel F K ∧ (∀ g, tateLine K p g = 1) ∧
      ∀ z : cycles (tateLine F p) (𝓝), Supported S ((absoluteConditions F p).cls z) →
        ∃ b : GK K → k, LC₁ (𝓝) b ∧
          s1 (tateLine K p) b = fun g h => z.val (Subgroup.inclusion (GK_antitone hFK) g)
            (Subgroup.inclusion (GK_antitone hFK) h) := by
  obtain ⟨n,hn⟩ := uniform_layer p hs
  obtain ⟨L,hL,e⟩ := cyclotomic_field F p n
  have hFL : F ≤ L := (GK_le_iff L F).mp (e.le.trans inf_le_left)
  have sub : GK L ≤ (modCyc (p^(n+1))).ker := e.le.trans inf_le_right
  exact ⟨L,hL,hFL,cyclotomic_unramified away e,cyclotomic_fixed sub,
    fun z hz => split_in_layer z odd hz hFL sub hn⟩

theorem splitting_layer (odd : 2 < p) (hs : S.Finite)
    (away : ∀ v ∉ S, ¬ v.resPrime.val ∣ p)
    (hu : Supported S ((absoluteConditions F p).cls z)) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ ∃ hFK : F ≤ K, ramKernel S ≤ GKrel F K ∧
      ∃ b : GK K → k, LC₁ (𝓝) b ∧
        s1 (tateLine K p) b = fun g h => z.val (Subgroup.inclusion (GK_antitone hFK) g)
          (Subgroup.inclusion (GK_antitone hFK) h) := by
  obtain ⟨L,hL,hFL,hN,_,split⟩ := common_layer odd hs away
  exact ⟨L,hL,hFL,hN,split z hu⟩

end ECPoints.Global.Cyclic

#print axioms ECPoints.Global.Cyclic.common_layer
#print axioms ECPoints.Global.Cyclic.splitting_layer
