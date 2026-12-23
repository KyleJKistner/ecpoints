import MRField.TrialCaps
import MRField.LayerLaw
import MRField.Shield

/-! # Uniform bound for every finite history satisfying the support and order limits -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical
namespace Auxiliary
open Local Place Finset IntermediateField Frobenius Ray Primes
variable {K M L : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [NumberField L]
  {n m : ℕ} [NeZero n] [NeZero m] {r : Nat.Primes}
open Primes.Cells Sites Euler Ray Symbols
variable {h : K ≤ L} {h' : K ≤ M} {s : Setup h m}
  {U X a : ℝ} {i j J : ℕ} {I : Type} [Fintype I] {t : I → FinPlace K}
open Prime.PIT CyclicTests
variable {Γ D : Type} [Group Γ] [Group D] {π : GK K →* Γ} {f : Γ →* D}
  {N : ℕ} [NeZero N] {R : Finset Nat.Primes}
variable {b : Kind ℕ} {cut : Bool} {ζ : M}
local notation "old" => exclude s.S t ∅
variable {B : ℕ}

theorem over_quiet (h' : K ≤ M) (hz : Quiet π R) : Quiet (overMap h' π) R := by
  intro r hr ι g hg
  exact Subtype.ext (hz r hr ι ⟨g.val,localGal_antitone ι h' g.prop⟩ hg)

theorem over_lc (h' : K ≤ M) (hc : IsLocallyConstant π) :
    IsLocallyConstant (overMap h' π) := by
  have hd : Continuous (descend h') := continuous_subtype_val.subtype_mk _
  exact IsLocallyConstant.desc _ (Subtype.val : overImage h' π → Γ)
    (hc.comp_continuous hd) Subtype.val_injective

def sufficient (s : Setup h m) (M : IntermediateField ℚ ℂ) [NumberField M]
    (a U X : ℝ) (i B : ℕ) :=
  Budget M (period m B) U X (allowance s B a) i

variable [Fintype Γ] [Fintype D]
  [Fintype (Opening (kind s byOrder) s.S U i j b)]
  [Nonempty (Opening (kind s byOrder) s.S U i j b)]

theorem budget_layer (w : layer s h' n b cut) [hg : (GKrel K M).Normal]
    (hm : M ≤ L) (hn : 1 < n) (hd : n ∣ m) (hζ : IsPrimitiveRoot ζ n)
    (hu : 1 ≤ U) (hs : ∀ v ∈ s.S, (v.resPrime.val : ℝ) ≤ U)
    (ho : Other s.S t U X i j) (ht : (Fintype.card I:ℝ) ≤ a*i)
    (hi : 1 ≤ i) (hb : sufficient s M a U X i B)
    (hπ : Function.Surjective π) (he : (f.comp π).ker = GKrel K L)
    (hg' : Nat.card Γ ≤ B) (hl : IsLocallyConstant π) (hq : Quiet π (exclude s.S t ∅)) :
    Nonempty (SampleLaw π f (8*width i) (fun x : Opening (kind s byOrder) s.S U i j b =>
      primeElement x.val.1)) := by
  have hq' := over_quiet h' hq
  have cap := (Shield.old s (byOrder (m := m)) ho hu hs).cap
  have hc := (avoid_over s t).below hm
  have exp := image_period h' (π := π) m hg'
  have z := Budget.apply hb (over_lc h' hl) (π.comp (descend h')).rangeRestrict_surjective
    exp (image_bound h' π s a hi hg') hc hq' (trial_cap s B hi ht t) cap j
  exact layer_law w hm hn hd hζ (period_dvd hd B) (zero_lt_one.trans_le hu) hs ho hπ he
    exp hc (fun g hg u hu => (z g hg u hu).2)

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.budget_layer
