import MRField.Release.Bridge.LocalCyclic

/-!
# Local completions and a cyclic character

Work at the places pointed by the given embedding, including the split
case. The inclusion on completed units agrees with the canonical
embeddings. The image of the upper completion in the local algebraic
closure is exactly the subgroup of units fixed by the character kernel.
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

variable (K) in
def embedUnit : (v).Completionˣ →* (Qpbar ℓ)ˣ :=
  Units.map (localMap K ι).toMonoidHom

lemma embedUnit_val (a : (v).Completionˣ) : (embedUnit K ι a).val = localMap K ι a.val := rfl

variable (K) in
lemma embedUnit_injective : Injective (embedUnit K ι) :=
  fun _ _ e => Units.ext ((localMap K ι).injective (congrArg Units.val e))

variable (K) in
lemma embedUnit_range (x : (Qpbar ℓ)ˣ) :
    x ∈ (embedUnit K ι).range ↔ ∀ g ∈ localGal K ι, g x.val = x.val := by
  constructor
  · rintro ⟨a,rfl⟩ g hg
    exact fix_localMap ι a.val hg
  · intro he
    obtain ⟨a,ha⟩ := (completionEquiv K ι).surjective ⟨x.val,(mem_localField K ι).mpr he⟩
    have h : localMap K ι a = x.val := congrArg Subtype.val ha
    have hn : a ≠ 0 := fun ez => x.ne_zero (by rw [← h,ez]; exact map_zero (localMap K ι))
    exact ⟨Units.mk0 a hn,Units.ext h⟩

variable (K) in
lemma localMap_continuous : Continuous (localMap K ι) :=
  (Isometry.of_dist_eq (fun x z => by
    rw [dist_eq_norm,← map_sub,norm_localMap,dist_eq_norm])).continuous

lemma map_completion (f : K →+* L) (hf : Place.comap f w = v) (g : GQp ℓ)
    (he : ∀ a, g (ι (inclQbar K a)) = ι (inclQbar L (f a))) (x : (v).Completion) :
    g (localMap K ι x) = localMap L ι (Place.map f hf x) := by
  refine (Place.denseRange_algebraMap (v)).induction_on x
    (isClosed_eq ((isometry_algHom g.toAlgHom).continuous.comp (localMap_continuous K ι))
      ((localMap_continuous L ι).comp (Place.continuous_map f hf))) ?_
  intro a
  change g (localMap K ι (algebraMap K _ a)) =
    localMap L ι (Place.map f hf (algebraMap K _ a))
  rw [Place.map_algebraMap,localMap_algebra,localMap_algebra,he]

lemma embed_map (x : (v).Completionˣ) :
    embedUnit L ι (Place.mapUnits aboveK x) = embedUnit K ι x := by
  apply Units.ext
  exact (map_completion ι _ aboveK 1 (fun _ => rfl) x.val).symm

omit [NumberField K] [NumberField L] in
include hker in
lemma kernel_eq (g : G) : Y g = 1 ↔ g.val ∈ localGal L ι := by
  change y (resK K ι g) = 1 ↔ _
  rw [← MonoidHom.mem_ker,← hker,mem_localGal]
  rfl

include hker hKL in
lemma fixed_eq (x : (Qpbar ℓ)ˣ) : x ∈ (embedUnit L ι).range ↔
    ∀ g : G, (Y g).toAdd = 0 → (B).act g x = x := by
  rw [embedUnit_range]
  constructor
  · intro hx g hg
    exact Units.ext (hx g.val ((kernel_eq ι y hker g).mp (congrArg ofAdd hg)))
  · intro hx g hg
    let a : G := ⟨g,localGal_antitone ι hKL hg⟩
    exact congrArg Units.val (hx a (congrArg toAdd ((kernel_eq ι y hker a).mpr hg)))

include hker in
lemma norm_split (hn : Y = 1) (a : (v).Completionˣ) :
    a ∈ (Place.normMap aboveK).range := by
  have hd : decompAt K ι ≤ GKrel K L := by
    rintro _ ⟨g,rfl⟩
    rw [hker,MonoidHom.mem_ker]
    exact DFunLike.congr_fun hn g
  have he : Place.relDeg (inc hKL) (w) = 1 := (decompAt_le_GKrel_iff hKL ι).mp hd
  refine ⟨Place.mapUnits aboveK a,?_⟩
  rw [Place.normMap_mapUnits]
  change a ^ Place.relDeg (inc hKL) (w) = a
  rw [he,pow_one]

omit [NumberField K] in
lemma local_lc (h : LC₁ (𝓝) y) : LC₁ (𝓝) (Y) :=
  fun g => ((continuous_resK K ι).tendsto g).eventually (h _)

end ECPoints.Global.LocalCyclic
#print axioms ECPoints.Global.LocalCyclic.map_completion
#print axioms ECPoints.Global.LocalCyclic.fixed_eq
#print axioms ECPoints.Global.LocalCyclic.norm_split
