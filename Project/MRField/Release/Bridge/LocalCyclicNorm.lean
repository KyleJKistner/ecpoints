import MRField.Release.Bridge.LocalCyclicCompletion

/-!
# Coordinate comparison of the two norm subgroups

The product over a section of the nonzero local character is exactly the
product over the stabilizer of the pointed place. Its value under the
completion embedding is the completed field norm.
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

omit [NumberField K] in
lemma local_surj (hn : Y ≠ 1) : Surjective (Y) := by
  have : Fact (Nat.card (Multiplicative k)).Prime :=
    ⟨by change (Nat.card k).Prime; rw [Nat.card_zmod]; exact Fact.out⟩
  exact MonoidHom.range_eq_top.mp ((Subgroup.eq_bot_or_eq_top_of_prime_card _).resolve_left
    (mt MonoidHom.range_eq_bot_iff.mp hn))

include hker in
lemma norm_formula (s : k → G) (hs : ∀ i, (Y (s i)).toAdd = i) (a : (w).Completionˣ) :
    ∏ i, (B).act (s i) (embedUnit L ι a) = embedUnit K ι (Place.normMap aboveK a) := by
  classical
  let := incAlg hKL
  have : (GKrel K L).Normal := hker.symm ▸ inferInstanceAs y.ker.Normal
  have : IsGalois K L := galoisRel hKL
  let D := MulAction.stabilizer Gal(L/K) (w)
  let d : G → D := fun g => ⟨restrictRel hKL (resK K ι g), by
    change restrictRel hKL (resK K ι g) ∈ MulAction.stabilizer Gal(L/K) (finPlace L ι).place
    rw [← map_restrictRel_decompAt hKL ι]
    exact ⟨_,⟨g,rfl⟩,rfl⟩⟩
  have hd : Surjective d := by
    rintro ⟨σ,hσ⟩
    change σ ∈ MulAction.stabilizer Gal(L/K) (finPlace L ι).place at hσ
    rw [← map_restrictRel_decompAt hKL ι] at hσ
    obtain ⟨_,⟨g,rfl⟩,rfl⟩ := hσ
    exact ⟨g,rfl⟩
  have eq (g j : G) : d g = d j ↔ (Y g).toAdd = (Y j).toAdd := by
    rw [Subtype.ext_iff]
    change restrictRel hKL (resK K ι g) = restrictRel hKL (resK K ι j) ↔ _
    rw [← inv_mul_eq_one,← map_inv,← map_mul,← MonoidHom.mem_ker,ker_restrictRel,
      hker,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
    exact toAdd.injective.eq_iff.symm
  have bij : Bijective (d ∘ s) := by
    constructor
    · intro i j hij
      have h := (eq (s i) (s j)).mp hij
      rwa [hs,hs] at h
    · intro τ
      obtain ⟨g,rfl⟩ := hd τ
      exact ⟨(Y g).toAdd,(eq _ _).mpr (hs _)⟩
  have hcom : Place.comap (algebraMap K L) (w) = v := aboveK
  rw [← embed_map ι hKL]
  change _ = embedUnit L ι (Place.mapUnits hcom (Place.normMap hcom a))
  rw [Place.mapUnits_normMap,map_prod]
  refine Fintype.prod_equiv (Equiv.ofBijective (d ∘ s) bij) _ _ ?_
  intro i
  apply Units.ext
  refine map_completion ι _ (Place.stabilizer_comap (d (s i))) (s i).val ?_ a.val
  intro r
  change (s i).val (ι (inclAlg L r)) =
    ι (inclAlg L (restrictRel hKL (resK K ι (s i)) r))
  rw [inclAlg_restrictRel,coe_resK,resQ_apply]

include hker hKL in
lemma isNorm_iff (hn : Y ≠ 1) (a : (v).Completionˣ) :
    (B).IsNorm (charCycle ι (Y) (local_lc ι y hy)) (embedUnit K ι a) ↔
      a ∈ (Place.normMap aboveK).range := by
  choose s hs using fun i => local_surj ι y hn (ofAdd i)
  have ht (i : k) : (Y (s i)).toAdd = i := congrArg toAdd (hs i)
  rw [ECPoints.Local.FieldBase.prod_iff _ _ s ht]
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨a',rfl⟩ := (fixed_eq ι y hKL hker x).mpr hx
    rw [norm_formula ι y hKL hker s ht] at he
    exact ⟨a',embedUnit_injective K ι he⟩
  · rintro ⟨a',rfl⟩
    exact ⟨embedUnit L ι a',(fixed_eq ι y hKL hker _).mp ⟨a',rfl⟩,
      norm_formula ι y hKL hker s ht _⟩

end ECPoints.Global.LocalCyclic

#print axioms ECPoints.Global.LocalCyclic.norm_formula
#print axioms ECPoints.Global.LocalCyclic.isNorm_iff
