import MRField.Release.Bridge.LocalCyclicSymbol

/-!
# The local norm quotient and the archive scalar cohomology group

At a nonsplit place the completed norm quotient maps isomorphically
to the actual scalar H². The restriction map to the character kernel
is zero. At split places the symbol vanishes and every unit is a norm.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000
namespace ECPoints.Global.LocalCyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open Selmer Selmer.Primitive Selmer.Bar Filter Topology Function
open Multiplicative
variable {K : IntermediateField ℚ ℂ} [NumberField K] {p ℓ : ℕ}
  [Fact p.Prime] [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "G" => localGal K ι
local notation "k" => ZMod p
local notation "ψ" => MonoidHom.comp (tateLine K p) (resK K ι)

open Arith.CFT.Kummer
variable {L : IntermediateField ℚ ℂ} [NumberField L]
  (y : GK K →* Multiplicative (ZMod p)) (hy : LC₁ (𝓝) y)
  (hKL : K ≤ L) (hker : GKrel K L = y.ker)
local notation "Y" => MonoidHom.comp y (resK K ι)
local notation "v" => Place.fin (finPlace K ι)
local notation "w" => Place.fin (finPlace L ι)
local notation "B" => base K p ι
local notation "aboveK" => FinPlace.over (comap_finPlace ι hKL)

open Selmer.ScalarRealization
local notation "M" => (Place.Completion v)ˣ
local notation "Q" => (Qpbar ℓ)ˣ

variable (d : localGal K ι →* Multiplicative (ZMod p)) (hd : LC₁ (𝓝) d)
  (H : Conditions ((tateLine K p).comp (resK K ι)) (𝓝))

include hker in
theorem symbol_ker :
    (symbol ι (Y) (local_lc ι y hy) H).ker = (Place.normMap aboveK).range := by
  ext a
  obtain ⟨x,hx,hκ⟩ := κ_ratio p ι a
  rw [MonoidHom.mem_ker]
  change H.cls (cupCycle ι (Y) (local_lc ι y hy) (chosen K p ι a)) = 0 ↔ _
  rw [H.cls_zero]
  exact local_norm_iff ι y hy hKL hker a x hx _ hκ

include hker in
theorem symbol_eq_one (a : M) :
    symbol ι (Y) (local_lc ι y hy) H a = 1 ↔ a ∈ (Place.normMap aboveK).range := by
  rw [← MonoidHom.mem_ker,symbol_ker ι y hy hKL hker]

def symbolEquiv (hn : Y ≠ 1) :
    M ⧸ (Place.normMap aboveK).range ≃* Multiplicative H.H2 :=
  (QuotientGroup.quotientMulEquivOfEq (symbol_ker ι y hy hKL hker H).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (symbol_surjective ι (Y) (local_lc ι y hy) H hn))

lemma symbolEquiv_mk (hn : Y ≠ 1) (a : M) :
    symbolEquiv ι y hy hKL hker H hn a = symbol ι (Y) (local_lc ι y hy) H a := rfl

include hd in
theorem res_zero (hn : d ≠ 1) (T : Conditions ((ψ).comp d.ker.subtype) (𝓝)) :
    ScalarRealization.res d.ker.subtype H T
      (fun g => continuous_subtype_val.tendsto g) = 0 := by
  apply LinearMap.ext
  intro u
  obtain ⟨z,rfl⟩ := H.cls_surjective u
  obtain ⟨lc,dz⟩ := mem_cycles.mp z.property
  exact (T.cls_zero (pull d.ker.subtype (fun g => continuous_subtype_val.tendsto g) (ψ) z)).mpr
    (restrict_kernel ι d hd hn lc dz)

def toOfficial : cycles ψ (𝓝) →ₗ[k] Z2 (B).T where
  toFun z := ⟨z.val,cycle₂ ι (mem_cycles.mp z.property).1 (mem_cycles.mp z.property).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (K p) in
theorem toOfficial_surjective : Surjective (toOfficial (K := K) (p := p) ι) := by
  intro z
  refine ⟨⟨z.val,mem_cycles.mpr ⟨?_,?_⟩⟩,rfl⟩
  · intro g j
    have he := z.property.1.eventually_eq (g,j)
    rw [nhds_prod_eq] at he
    obtain ⟨U,hU,V,hV,a⟩ := mem_prod_iff.mp he
    exact ⟨U,hU,V,hV,fun r hr t ht => a (a := (r,t)) ⟨hr,ht⟩⟩
  · funext g j i
    have e := z.property.2 g j i
    rw [line_apply] at e
    simp only [Boundary.d₂,Pi.zero_apply]
    rw [sub_add_eq_add_sub,sub_sub,sub_eq_zero]
    exact e

theorem cls_iff (z : cycles ψ (𝓝)) :
    H.cls z = 0 ↔ LocalCoh.cls (B).T (toOfficial ι z) = 0 := by
  rw [H.cls_zero,LocalCoh.cls_eq_zero]
  have eq (a : G → k) : LocalCoh.d (B).T a = d₁ ψ a := by
    funext g j
    rw [LocalCoh.d_apply,line_apply]
    rfl
  simp only [eq,IsLocallyConstant.iff_eventually_eq]
  rfl

def compareH : H.H2 →ₗ[k] LocalCoh.H (B).T :=
  (LinearMap.range H.cob).liftQ ((LocalCoh.cls (B).T).comp (toOfficial ι)) (by
    intro z hz
    exact (cls_iff ι H z).mp (Submodule.Quotient.mk_eq_zero _ |>.mpr hz))

def scalarEquiv : H.H2 ≃ₗ[k] LocalCoh.H (B).T := by
  refine LinearEquiv.ofBijective (compareH ι H) ⟨?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro u
    obtain ⟨z,rfl⟩ := H.cls_surjective u
    exact (cls_iff ι H z).mpr
  · intro u
    obtain ⟨z,rfl⟩ := LocalCoh.cls_surjective u
    obtain ⟨t,rfl⟩ := toOfficial_surjective K p ι z
    exact ⟨H.cls t,rfl⟩

theorem h2_line : Nonempty (k ≃ₗ[k] H.H2) := by
  obtain ⟨e⟩ := ECPoints.Local.Top.H_line (B)
  exact ⟨e.trans (scalarEquiv ι H).symm⟩

theorem h2_card : Nat.card H.H2 = p := by
  obtain ⟨e⟩ := h2_line ι H
  exact (Nat.card_congr e.symm.toEquiv).trans (Nat.card_zmod _)

end ECPoints.Global.LocalCyclic
#print axioms ECPoints.Global.LocalCyclic.symbolEquiv
#print axioms ECPoints.Global.LocalCyclic.res_zero
#print axioms ECPoints.Global.LocalCyclic.h2_card
