import MRField.Release.Bridge.ProcyclicField
import MRField.Release.Bridge.LocalCyclic

/-!
# A single Kummer cup for every supported scalar class

Restrict to the absolute Galois group of the cyclic field. At places
detected by the character the local restriction theorem applies.
Elsewhere the original class is assumed locally trivial. Absolute
detection over the cyclic field supplies the primitive on the kernel,
and the relative kernel formula gives the global Kummer cup.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
namespace ECPoints.Global.Procyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Function Filter Selmer Selmer.Bar Selmer.Primitive
open scoped Topology

variable {K L : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  (S : Set (FinPlace K)) (y : GK K →* Multiplicative (ZMod p)) {z : GK K → GK K → ZMod p}

/-- Local solvability at the entire decomposition group, in Tate coordinates. -/
def SolvableAt (z : GK K → GK K → ZMod p) {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : qbar →+* Qpbar ℓ) : Prop :=
  ∃ b : localGal K ι → ZMod p, LC₁ (𝓝) b ∧
    s1 ((tateLine K p).comp (resK K ι)) b = fun g h => z (resK K ι g) (resK K ι h)

/-- The corresponding primitive on the kernel of the localized character. -/
def SolvableOnKernel (y : GK K →* Multiplicative (ZMod p)) (z : GK K → GK K → ZMod p)
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) : Prop :=
  let D := (y.comp (resK K ι)).ker
  ∃ b : D → ZMod p, LC₁ (𝓝) b ∧
    s1 (((tateLine K p).comp (resK K ι)).comp D.subtype) b =
      fun g h => z (resK K ι g.val) (resK K ι h.val)

omit [NumberField K] in
theorem SolvableAt.restrict {ℓ : ℕ} [Fact ℓ.Prime] {ι : qbar →+* Qpbar ℓ}
    (h : SolvableAt z ι) : SolvableOnKernel y z ι := by
  obtain ⟨b,hb,db⟩ := h
  let D := (y.comp (resK K ι)).ker
  refine ⟨b ∘ D.subtype,fun g => continuous_subtype_val.continuousAt (hb g.val),?_⟩
  funext g h
  exact congrFun (congrFun db g.val) h.val

theorem solvable_kernel (hy : LC₁ (𝓝) y) (hz : LC₂ (𝓝) z)
    (hd : s2 (tateLine K p) z = 0) {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
    (h : y.comp (resK K ι) = 1 → SolvableAt z ι) : SolvableOnKernel y z ι := by
  by_cases e : y.comp (resK K ι) = 1
  · exact (h e).restrict y
  have C := (scalar_cycle (lc_tateLine K p) hz hd).pull (resK K ι) (continuous_resK K ι)
  exact LocalCyclic.restrict_kernel ι _ (lc_local y ι hy) e C.lc C.cocycle


section Restrict

omit [NumberField K] in
/-- Identify solvability over the kernel by absolute detection over its field.
The character need not be nontrivial here. -/
theorem primitive_on_kernel [NumberField L] (hKL : K ≤ L) (e : GKrel K L = y.ker)
    (odd : 2 < p) (hz : LC₂ (𝓝) z) (hd : s2 (tateLine K p) z = 0)
    (kernel : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ), SolvableOnKernel y z ι) :
    ∃ b : y.ker → ZMod p, LC₁ (𝓝) b ∧
      s1 ((tateLine K p).comp y.ker.subtype) b = fun g h => z g.val h.val := by
  let r := Subgroup.inclusion (GK_antitone hKL)
  have cr : Continuous r := continuous_subtype_val.subtype_mk _
  let w (g h : GK L) := z (r g) (r h)
  have C := (scalar_cycle (lc_tateLine K p) hz hd).pull r cr
  have localSplit : FiniteSplits (tateLine L p) w := by
    intro ℓ hl ι
    let u := Subgroup.inclusion (localGal_antitone ι hKL)
    let D := (y.comp (resK K ι)).ker
    have sub (g : localGal L ι) : u g ∈ D := by
      change resK K ι (u g) ∈ y.ker
      rw [← e]
      exact g.property
    let t := u.codRestrict D sub
    have cu : Continuous u := continuous_subtype_val.subtype_mk _
    have ct : Continuous t := cu.subtype_mk _
    obtain ⟨b,hb,db⟩ := kernel ℓ ι
    refine ⟨b ∘ t,fun g => ct.continuousAt (hb (t g)),?_⟩
    funext g h
    have eq := congrFun (congrFun db (t g)) (t h)
    rw [s1,← map_mul] at eq
    exact eq
  obtain ⟨a,ha,da⟩ := absolute_scalar odd (lc_tateLine L p) C.lc C.cocycle localSplit
  let t : y.ker →* GK L :=
    ((GK K).subtype.comp y.ker.subtype).codRestrict (GK L) fun g => by
      change g.val ∈ GKrel K L
      rw [e]
      exact g.property
  have ct : Continuous t := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  refine ⟨a ∘ t,fun g => ct.continuousAt (ha (t g)),?_⟩
  funext g h
  have eq := congrFun (congrFun da (t g)) (t h)
  rw [s1,← map_mul] at eq
  exact eq

end Restrict


/-- The character may be tested exactly at the places where its local
restriction is trivial. -/
theorem cup_of_split_places (odd : 2 < p) (hy : LC₁ (𝓝) y) (sur : Surjective y)
    (hz : LC₂ (𝓝) z) (hd : s2 (tateLine K p) z = 0)
    (split : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ),
      y.comp (resK K ι) = 1 → SolvableAt z ι) :
    ∃ (a : Kˣ) (c : GK K → ZMod p), LC₁ (𝓝) c ∧
      s1 (tateLine K p) c = fun g h => z g h - Kummer.cocycle p a g * (y h).toAdd := by
  obtain ⟨b,hb,db⟩ := primitive_on_kernel y (galCharacter y hy).le_H (fixed_kernel y hy)
    odd hz hd (fun ℓ _ ι => solvable_kernel y hy hz hd ι (split ℓ ι))
  exact relative_kernel y hy sur hz hd hb db

theorem solvable_at_character_one {a : Kˣ} {c : GK K → ZMod p}
    (hc : LC₁ (𝓝) c)
    (dc : s1 (tateLine K p) c = fun g h => z g h - Kummer.cocycle p a g * (y h).toAdd)
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) (h : y.comp (resK K ι) = 1) :
    SolvableAt z ι := by
  refine ⟨c ∘ resK K ι,fun g => (continuous_resK K ι).continuousAt (hc (resK K ι g)),?_⟩
  funext g i
  have eq := congrFun (congrFun dc (resK K ι g)) (resK K ι i)
  have hi : (y (resK K ι i)).toAdd = 0 :=
    congrArg Multiplicative.toAdd (DFunLike.congr_fun h i)
  rw [s1,← map_mul,hi,mul_zero,sub_zero] at eq
  exact eq

theorem cup_iff_split_places (odd : 2 < p) (hy : LC₁ (𝓝) y) (sur : Surjective y)
    (hz : LC₂ (𝓝) z) (hd : s2 (tateLine K p) z = 0) :
    (∃ (a : Kˣ) (c : GK K → ZMod p), LC₁ (𝓝) c ∧
      s1 (tateLine K p) c = fun g h => z g h - Kummer.cocycle p a g * (y h).toAdd) ↔
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ),
      y.comp (resK K ι) = 1 → SolvableAt z ι :=
  ⟨fun ⟨_,_,hc,dc⟩ _ _ ι h => solvable_at_character_one y hc dc ι h,
    cup_of_split_places y odd hy sur hz hd⟩


theorem pointAt_trivial {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
    (h : y.comp (resK K ι) = 1) :
    y.comp (resK K (pointAt (finPlace K ι))) = 1 := by
  obtain ⟨σ,u,_,e⟩ := embedding_comparison (finPlace_pointAt (finPlace K ι))
  apply MonoidHom.ext
  intro g
  have a : y (resK K ι (u g)) = 1 := DFunLike.congr_fun h (u g)
  rw [e,MulAut.conj_apply,map_mul,map_mul,map_inv,mul_right_comm,mul_inv_cancel,one_mul] at a
  exact a

theorem solvable_of_pointAt (hz : LC₂ (𝓝) z) (hd : s2 (tateLine K p) z = 0)
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
    (h : SolvableAt z (pointAt (finPlace K ι))) : SolvableAt z ι :=
  (scalar_cycle (lc_tateLine K p) hz hd).from_pointAt (K := K)
    (MonoidHom.id (GK K)) continuous_id ι h


/-- If the character detects all of S and the absolute class is supported
in S, it is the desired global Kummer cup. S need not be finite here. -/
theorem supported_cup (odd : 2 < p) (hy : LC₁ (𝓝) y) (sur : Surjective y)
    (test : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ),
      finPlace K ι ∈ S → y.comp (resK K ι) ≠ 1)
    (hz : LC₂ (𝓝) z) (hd : s2 (tateLine K p) z = 0)
    (outside : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ),
      finPlace K ι ∉ S → SolvableAt z ι) :
    ∃ (a : Kˣ) (c : GK K → ZMod p), LC₁ (𝓝) c ∧
      s1 (tateLine K p) c = fun g h => z g h - Kummer.cocycle p a g * (y h).toAdd :=
  cup_of_split_places y odd hy sur hz hd
    (fun ℓ _ ι h => outside ℓ ι (fun hv => test ℓ ι hv h))

/-- Both hypotheses can be checked at just the designated embedding over
each place. -/
theorem supported_cup_pointAt (odd : 2 < p) (hy : LC₁ (𝓝) y) (sur : Surjective y)
    (test : ∀ v ∈ S, y.comp (resK K (pointAt v)) ≠ 1)
    (hz : LC₂ (𝓝) z) (hd : s2 (tateLine K p) z = 0)
    (outside : ∀ v ∉ S, SolvableAt z (pointAt v)) :
    ∃ (a : Kˣ) (c : GK K → ZMod p), LC₁ (𝓝) c ∧
      s1 (tateLine K p) c = fun g h => z g h - Kummer.cocycle p a g * (y h).toAdd :=
  supported_cup S y odd hy sur
    (fun _ _ ι hv h => test _ hv (pointAt_trivial y ι h))
    hz hd (fun _ _ ι hv => solvable_of_pointAt hz hd ι (outside _ hv))

end ECPoints.Global.Procyclic
#print axioms ECPoints.Global.Procyclic.primitive_on_kernel
#print axioms ECPoints.Global.Procyclic.cup_iff_split_places
#print axioms ECPoints.Global.Procyclic.supported_cup
#print axioms ECPoints.Global.Procyclic.supported_cup_pointAt
