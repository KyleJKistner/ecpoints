import MRField.Release.Bridge.ScalarTransfer
import OAI.NumberTheory.Transcendence.Arith.Local.Defs
import OAI.NumberTheory.Transcendence.Shared.ModCyc

/-!
# A splitting field of degree prime to p

Simultaneously kill a continuous prime-field character and the actions
on fourth and p-th roots. All three character groups have order prime
to the odd prime p. No normality of the original field over ℚ is used.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ECPoints.Global
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Selmer.Primitive Filter Topology

theorem roots_of_trivial {K : IntermediateField ℚ ℂ} {m : ℕ} [NeZero m]
    (h : ∀ g ∈ GK K, modCyc m g = 1) (z : ℂ) (hz : z^m = 1) : z ∈ K := by
  let x : qbar := ⟨z,mem_algebraicClosure_iff.mpr
    (IsAlgebraic.of_pow (NeZero.pos m) (by rw [hz]; exact isAlgebraic_one))⟩
  obtain ⟨a,ha⟩ := exists_tateChar (n := m) (z := x) (Subtype.ext hz)
  refine (forall_GK_apply_eq_iff K (x := x)).mp fun g hg => ?_
  rw [← ha,gal_tateChar,h g hg,Units.val_one,one_mul]

abbrev SplitGroup (p : ℕ) := (ZMod p)ˣ × (ZMod p)ˣ × (ZMod 4)ˣ

theorem split_order {p : ℕ} [Fact p.Prime] (odd : 2 < p) :
    ¬p ∣ Nat.card (SplitGroup p) := by
  have hp : p.Prime := Fact.out
  have hn : ¬p ∣ p-1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h2 : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) odd
  rw [SplitGroup,Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,ZMod.card_units_eq_totient,
    Nat.totient_prime hp,show Nat.totient 4 = 2 by decide,hp.dvd_mul,hp.dvd_mul]
  exact fun hh => hh.elim hn (fun x => x.elim hn h2)

variable {F : IntermediateField ℚ ℂ} {p : ℕ} (ψ : GK F →* ZMod p)

def splitMap : GK F →* SplitGroup p :=
  ψ.toHomUnits.prod (((modCyc p).prod (modCyc 4)).comp (GK F).subtype)

theorem split_lc (hψ : LC₁ (𝓝) ψ) : LC₁ (𝓝) (splitMap ψ) := by
  have e (n : ℕ) := (IsLocallyConstant.iff_eventually_eq _).mp (isLocallyConstant_modCyc n)
  intro g
  filter_upwards [hψ g,(continuous_subtype_val.tendsto g).eventually (e p g),
    (continuous_subtype_val.tendsto g).eventually (e 4 g)] with g' h h' h''
  exact Prod.ext (Units.ext h) (Prod.ext h' h'')

theorem split_field [NumberField F] (hψ : LC₁ (𝓝) ψ) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧
      GK K = (splitMap ψ).ker.map (GK F).subtype := by
  apply exists_GK_eq
  rw [Subgroup.coe_map]
  apply (isOpen_GK F).isOpenEmbedding_subtypeVal.isOpenMap
  refine isOpen_iff_mem_nhds.mpr fun g hg => ?_
  filter_upwards [split_lc ψ hψ g] with y hy
  exact MonoidHom.mem_ker.mpr (hy.trans hg)

namespace Split
variable {K : IntermediateField ℚ ℂ}
  (eq : GK K = (splitMap ψ).ker.map (GK F).subtype)

include eq in
theorem le : GK K ≤ GK F := by
  rw [eq]
  rintro _ ⟨x,_,rfl⟩
  exact x.property

include eq in
theorem in_ker (g : GK K) : Subgroup.inclusion (le ψ eq) g ∈ (splitMap ψ).ker := by
  have hg : g.val ∈ (splitMap ψ).ker.map (GK F).subtype := eq ▸ g.property
  obtain ⟨x,hx,h⟩ := hg
  rwa [show Subgroup.inclusion (le ψ eq) g = x from Subtype.ext h.symm]

theorem coeff (g : GK K) : ψ (Subgroup.inclusion (le ψ eq) g) = 1 :=
  congrArg (fun t : SplitGroup p => t.1.val) (MonoidHom.mem_ker.mp (in_ker ψ eq g))

include eq in
theorem mu [NeZero p] : ∀ z : ℂ, z^p = 1 → z ∈ K :=
  roots_of_trivial fun g hg => congrArg (fun t : SplitGroup p => t.2.1)
    (MonoidHom.mem_ker.mp (in_ker ψ eq ⟨g,hg⟩))

include eq in
theorem imag : Complex.I ∈ K :=
  roots_of_trivial (m := 4) (fun g hg => congrArg (fun t : SplitGroup p => t.2.2)
    (MonoidHom.mem_ker.mp (in_ker ψ eq ⟨g,hg⟩))) _ Complex.I_pow_four

def toField : (splitMap ψ).ker →* GK K :=
  ((GK F).subtype.comp (splitMap ψ).ker.subtype).codRestrict (GK K) fun g => by
    rw [eq]
    exact ⟨g.val,g.property,rfl⟩

theorem continuous_toField : Continuous (toField ψ eq) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

end Split

variable {K : IntermediateField ℚ ℂ}

theorem local_le (h : GK K ≤ GK F) {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : qbar →+* Qpbar ℓ) : localGal K ι ≤ localGal F ι :=
  fun _ hg => h hg

theorem lc₂_of_continuous {G H A : Type} [TopologicalSpace G] [TopologicalSpace H]
    {z : G → G → A} (hz : LC₂ (𝓝) z) {f : H → G} (hf : Continuous f) :
    LC₂ (𝓝) (fun g h => z (f g) (f h)) := by
  intro g h
  obtain ⟨U,hU,V,hV,he⟩ := hz (f g) (f h)
  exact ⟨_,(hf.tendsto g) hU,_,(hf.tendsto h) hV,fun _ ha _ hb => he _ ha _ hb⟩

end ECPoints.Global

#print axioms ECPoints.Global.split_field
#print axioms ECPoints.Global.Split.mu
