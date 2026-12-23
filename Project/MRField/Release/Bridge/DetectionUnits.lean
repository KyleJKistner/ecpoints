import MRField.Release.Bridge.LocalCyclicQuotient
import MRField.Release.Bridge.ProcyclicGlobal
import MRField.Release.Bridge.CyclicReciprocity
import MRField.Release.Bridge.KummerApprox
import OAI.NumberTheory.Transcendence.Arith.SUnitDirichlet

/-!
# Counting the actual S-unit source of Kummer characters

The index calculation uses the public augmented S-unit theorem and
finite-cokernel index of openai/math. The closely related lemma
CFT.Kummer.index_units in Arith/CFT/Existence is private. This version
also counts finite places and proves the absence of real factors.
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

variable (K) in
def support (s : Set Nat.Primes) : Set (FinPlace K) := {v | v.resPrime ∈ s}

variable (K s) in
def sites : (InfinitePlace K ⊕ (support K s)) ≃ Arith.places K s where
  toFun
    | .inl u => ⟨.inf u, trivial⟩
    | .inr a => ⟨.fin a.val,a.property⟩
  invFun
    | ⟨.inf u,_⟩ => .inl u
    | ⟨.fin a,h⟩ => .inr ⟨a,h⟩
  left_inv := by rintro (_ | _); all_goals rfl
  right_inv := by rintro ⟨_ | _,_⟩; all_goals rfl

variable (K) in
lemma support_finite (hs : s.Finite) : (support K s).Finite := by
  have : Finite (Arith.places K s) := places_finite hs
  exact (Finite.of_injective (sites K s ∘ Sum.inr)
    ((sites K s).injective.comp Sum.inr_injective))

variable (fix : ∀ g, tateLine K p g = 1)
include fix in
lemma primitive : ∃ ζ : K, IsPrimitiveRoot ζ p := by
  have h : (tateRoot p : ℂ) ∈ K :=
    (forall_GK_apply_eq_iff K).mp fun g hg => by
      rw [gal_tateRoot,show (modCyc p g).val = 1 from fix ⟨g,hg⟩,tateChar_one]
  let ζ : K := ⟨_,h⟩
  have he : inclQbar K ζ = tateRoot p := rfl
  exact ⟨ζ, IsPrimitiveRoot.of_map_of_injective
    (f := inclQbar K) (by rw [he]; exact isPrimitiveRoot_tateRoot _) (inclQbar K).injective⟩

include fix in
lemma real_zero (odd : 2 < p) : InfinitePlace.nrRealPlaces K = 0 := by
  obtain ⟨ζ,hζ⟩ := primitive fix
  exact InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt odd hζ

include fix in
lemma all_complex (odd : 2 < p) (u : InfinitePlace K) : u.IsComplex := by
  refine u.isReal_or_isComplex.resolve_left (fun hu => ?_)
  have h : IsEmpty {v : InfinitePlace K // v.IsReal} :=
    Fintype.card_eq_zero_iff.mp (real_zero fix odd)
  exact h.false ⟨u,hu⟩

include fix in
lemma card_places (odd : 2 < p) (hs : s.Finite) :
    Nat.card (Arith.places K s) = Nat.card (support K s) + Module.finrank ℚ K / 2 := by
  have : Finite (support K s) := support_finite K hs
  have h := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [← Nat.card_congr (sites K s),Nat.card_sum,Nat.card_eq_fintype_card (α := InfinitePlace K),
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  rw [real_zero fix odd] at h ⊢
  omega

local notation "A" => Additive (SUnits K s) × ℤ

lemma root_mem (r : rootsOfUnity p K) : r.val ∈ SUnits K s := by
  refine mem_SUnits.mpr fun v _ => ?_
  have h : v.abv r.val ^ p = 1 := by
    rw [← map_pow,← Units.val_pow_eq_pow_val,show r.val^p = 1 from r.property]
    exact map_one _
  exact (pow_eq_one_iff_of_nonneg (v.abv.nonneg _) (NeZero.ne p)).mp h

variable (K p s) in
def augmented_kernel :
    (nsmulAddMonoidHom (α := A) p).ker ≃ rootsOfUnity p K where
  toFun z := ⟨z.val.1.toMul.val,congrArg (fun x : A => x.1.toMul.val) z.property⟩
  invFun r := ⟨(Additive.ofMul ⟨r.val,root_mem r⟩,0),
    Prod.ext (Additive.toMul.injective (Subtype.ext r.property)) (smul_zero p)⟩
  left_inv z := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    have hz : p • z.val.2 = 0 := congrArg Prod.snd z.property
    exact (nsmul_right_injective (NeZero.ne p) (hz.trans (smul_zero p).symm)).symm
  right_inv _ := rfl

include fix in
lemma unit_index (hs : s.Finite) :
    (powMonoidHom (α := SUnits K s) p).range.index = p ^ Nat.card (Arith.places K s) := by
  let := (places_finite (K := K) hs).fintype
  obtain ⟨ζ,hζ⟩ := primitive fix
  let f := (SUnits.augmented (K := K) (S := s)).toAddMonoidHom
  have hfin : Finite (_ ⧸ f.range) := SUnits.augmented_cokernel_finite
  have e := nsmul_index_of_finite_coker p (nsmul_right_injective (NeZero.ne p))
    f SUnits.augmented_injective ⟨Nat.card_pos.ne'⟩
  rw [Nat.card_congr (augmented_kernel K p s),hζ.card_rootsOfUnity,
    nsmul_index_prod,nsmul_index_pi_const,nsmul_index_int] at e
  rw [Nat.card_eq_fintype_card]
  exact mul_right_cancel₀ (NeZero.ne p) e

end ECPoints.Global.Detection
#print axioms ECPoints.Global.Detection.unit_index
#print axioms ECPoints.Global.Detection.card_places
