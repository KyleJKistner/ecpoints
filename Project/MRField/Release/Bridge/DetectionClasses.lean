import MRField.Release.Bridge.DetectionUnits

/-!
# Continuous Kummer characters on the restricted Galois group

A Tate-line trivialization makes the Kummer map additive in the unit
and kills principal cocycles. Off the rational support the unit symbols
kill inertia. Their kernel is exactly the p-th powers among S-units.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
namespace ECPoints.Global.Detection
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open Selmer Selmer.Primitive Selmer.Bar Filter Topology Function
open Multiplicative NumberField
open scoped Classical
variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ}
  [Fact p.Prime] {s : Set Nat.Primes}
local notation "k" => ZMod p

variable (fix : ∀ g, tateLine K p g = 1) (hp : (⟨p,Fact.out⟩ : Nat.Primes) ∈ s)
local notation "S" => support K s
local notation "Γ" => GKS S
local notation "π" => QuotientGroup.mk' (ramKernel S)
local notation "U" => SUnits K s
local notation "X" => Z (trivR k (GKS S))

include hp in
lemma away (v : FinPlace K) (hv : v ∉ S) : ¬ v.resPrime.val ∣ p := by
  intro h
  have he : v.resPrime = (⟨p,Fact.out⟩ : Nat.Primes) :=
    Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.resPrime.property Fact.out).mp h)
  exact hv (he.symm ▸ hp : v.resPrime ∈ s)

include hp in
lemma no_ram (a : U) :
    ramKernel S ≤ (Kummer.character fix a.val).ker := by
  have hc := ((IsLocallyConstant.iff_eventually_eq _).mpr (Kummer.lc p a.val)).isClosed_fiber 0
  apply ramKernel_le_normal _ hc
  rintro v hv _ ⟨i,hi,rfl⟩
  have hn : ‖pointAt v (inclQbar K a.val)‖ = 1 := by
    change ‖emb K (pointAt v) a.val‖ = 1
    rw [← abv_finPlace,finPlace_pointAt]
    exact mem_SUnits.mp a.property v hv
  exact Kummer.trivial_of_unit p a.val (pointAt v) (away hp v hv) hn i hi

def χ (a : U) : Γ →* Multiplicative k :=
  QuotientGroup.lift (ramKernel S) (Kummer.character fix a.val) (no_ram fix hp a)

lemma χ_lc (a : U) : IsLocallyConstant (χ fix hp a) := by
  intro V
  rw [← (QuotientGroup.isQuotientMap_mk (ramKernel S)).isOpen_preimage]
  exact (((IsLocallyConstant.iff_eventually_eq _).mpr (Kummer.lc p a.val)).comp ofAdd) V

def cycle (a : U) : X :=
  ⟨fun g => (χ fix hp a g).toAdd,(χ_lc fix hp a).comp toAdd,
    fun g h => by
      change (χ fix hp a (g*h)).toAdd = (χ fix hp a h).toAdd + (χ fix hp a g).toAdd
      rw [map_mul,add_comm]
      rfl⟩

lemma cycle_apply (a : U) (g : GK K) :
    (cycle fix hp a).val (π g) = Kummer.cocycle p a.val g := rfl

lemma cycle_symbol (a : U) {ζ : K} (hζ : IsPrimitiveRoot ζ p) (g : GK K) :
    tateChar p ((cycle fix hp a).val (π g)) = CFT.Kummer.symbol hζ a.val g :=
  Kummer.char_eq p a.val g

lemma cycle_mul (a b : U) : cycle fix hp (a*b) = cycle fix hp a + cycle fix hp b := by
  obtain ⟨ζ,hζ⟩ := primitive fix
  apply Subtype.ext
  funext g
  obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (ramKernel S) g
  apply injective_tateChar p
  change tateChar p ((cycle fix hp (a*b)).val (π t)) =
    tateChar p ((cycle fix hp a).val (π t) + (cycle fix hp b).val (π t))
  rw [AddChar.map_add_eq_mul,cycle_symbol fix hp _ hζ,cycle_symbol fix hp _ hζ,
    cycle_symbol fix hp _ hζ,Subgroup.coe_mul,map_mul,CFT.Char.mul_apply]

def family : U →* Multiplicative (X) :=
  MonoidHom.mk' (fun a => ofAdd (cycle fix hp a))
    (fun a b => congrArg ofAdd (cycle_mul fix hp a b))

lemma family_ker : (family fix hp).ker = (powMonoidHom (α := U) p).range := by
  obtain ⟨ζ,hζ⟩ := primitive fix
  ext a
  rw [MonoidHom.mem_ker]
  change cycle fix hp a = 0 ↔ ∃ x, x^p = a
  rw [CFT.Kummer.unit_pow,← CFT.Kummer.symbol_eq_one hζ]
  constructor
  · intro h
    apply CFT.Char.ext
    intro g
    rw [← cycle_symbol fix hp a hζ,h,CFT.Char.one_apply]
    exact AddChar.map_zero_eq_one _
  · intro h
    apply Subtype.ext
    funext g
    obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (ramKernel S) g
    apply injective_tateChar p
    change tateChar p ((cycle fix hp a).val (π t)) = tateChar p 0
    rw [cycle_symbol fix hp _ hζ,h,CFT.Char.one_apply,AddChar.map_zero_eq_one]

def space : Submodule k (X) :=
  AddSubgroup.toZModSubmodule p
    (MonoidHom.toAdditiveLeft (family fix hp)).range

lemma space_mem (z : X) : z ∈ space fix hp ↔ ∃ a, cycle fix hp a = z := Iff.rfl

lemma space_card (hs : s.Finite) :
    Nat.card (space fix hp) = p ^ Nat.card (Arith.places K s) := by
  rw [← unit_index fix hs,← family_ker fix hp,Subgroup.index_ker]
  rfl

lemma space_finite (hs : s.Finite) : Finite (space fix hp) :=
  Nat.finite_of_card_ne_zero (by rw [space_card fix hp hs]; exact NeZero.ne _)

lemma space_rank (odd : 2 < p) (hs : s.Finite) :
    Module.finrank k (space fix hp) = Nat.card (S) + Module.finrank ℚ K / 2 := by
  let := space_finite fix hp hs
  have he := (Module.natCard_eq_pow_finrank (K := k) (V := space fix hp))
  rw [Nat.card_zmod,space_card fix hp hs,card_places fix odd hs] at he
  exact (pow_right_strictMono₀ (Fact.out : p.Prime).one_lt).injective he.symm

end ECPoints.Global.Detection
#print axioms ECPoints.Global.Detection.space_rank
