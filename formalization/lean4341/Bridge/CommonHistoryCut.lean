import Bridge.CommonHistorySupport

/-!
# Remove both support marks from the field exposed to a new pair

The old support keeps all nonquiet places and a finite list of split
quiet places. The list includes the previous positions. One extra split
quiet place may be retained to obtain a second label distinct from p.
The two labels used in the full ambient proof need not be kept.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Statement ECPoints.Curve
open ECPoints.Global ECPoints.Global.RelativeVariety Residues ECPoints.Global.NorthBridge
open Selmer Selmer.Primitive ECPoints.PrimePowerSwitch
open scoped Classical Fin.CommRing ECPoints.Tate Topology

variable {p : Nat.Primes} {k : ℕ} {I T : Type}
    {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}



open Selmer.SwitchRing.Frame.Arithmetic


namespace RetainedSites.Pair
variable {S : SwitchSource E χ δ} {B : RetainedSites S} (Q : Pair B)

structure Cut (Q : Pair B) where
  previous : Finset Nat.Primes
  includes : B.previous ⊆ previous
  retained : (↑previous : Set Nat.Primes) ⊆ S.sites
  silent : ∀ v ∈ previous, Quiet E p v
  split : ∀ v ∈ previous, p.val ∣ v.val - 1
  fresh₀ : Q.left ∉ previous
  fresh₁ : Q.right ∉ previous
  label : Nat.Primes
  different : label ≠ p
  member : (label ∈ S.sites ∧ ¬Quiet E p label) ∨ label ∈ previous

namespace Cut
variable {Q} (P : Cut Q)

def support : Set Nat.Primes := {v | (v ∈ S.sites ∧ ¬Quiet E p v) ∨ v ∈ P.previous}

theorem support_eq :
    P.support = priorSupport E χ ∅ P.previous := by
  ext v
  constructor
  · rintro (⟨hv,hn⟩|h)
    · have hv' : v ∈ priorSupport E χ (markedSet S.marks) B.previous :=
        B.prior_support ▸ (show v ∈ B.support from Or.inl ⟨hv,hn⟩)
      rcases hv' with h|h|h
      · exact Or.inl h
      · exact (hn (B.aux.quiet v h)).elim
      · exact (hn (B.silent v h)).elim
    exact Or.inr (Or.inr h)
  rintro (⟨hv,hn⟩|hv|hv)
  · exact Or.inl ⟨S.includes (hv.imp_right Or.inl),hn⟩
  · exact hv.elim
  exact Or.inr hv

theorem contains : (↑P.previous : Set Nat.Primes) ⊆ P.support :=
  fun _ h => Or.inr h

theorem sub : P.support ⊆ S.sites :=
  fun _ hv => hv.elim And.left (fun h => P.retained h)

theorem prime : p ∈ P.support :=
  Or.inl ⟨S.prime, fun h => h.away rfl⟩

def marks : Prime.Marks P.support :=
  ⟨⟨p,P.prime⟩, ⟨P.label,P.member⟩, fun he => P.different (congrArg Subtype.val he.symm)⟩


theorem oldOmitted (q : Nat.Primes) (h : q ∈ S.sites) (ho : q ∉ P.support) :
    Quiet E p q :=
  Classical.byContradiction fun hn => ho (Or.inl ⟨h,hn⟩)

theorem oldGood (q : Nat.Primes) (ho : q ∉ P.support) : Ramification.Good E q := by
  by_cases h : q ∈ S.sites
  · exact (P.oldOmitted q h ho).good
  exact S.good q h

def sites : JetSites p where
  earlier := P.support
  aux := P.marks
  hp := P.prime
  previous := P.previous
  contains := P.contains
  left := Q.left
  right := Q.right
  distinct := Q.distinct
  fresh₀ := fun h => h.elim (fun e => e.2 Q.quiet₀) P.fresh₀
  fresh₁ := fun h => h.elim (fun e => e.2 Q.quiet₁) P.fresh₁
  split := by
    rintro q (h | rfl | rfl)
    · exact P.split q h
    · exact Q.split₀
    · exact Q.split₁

theorem quiet (q : Nat.Primes)
    (hq : q ∈ P.sites.previous ∨ q = P.sites.left ∨ q = P.sites.right) : Quiet E p q := by
  rcases hq with h | rfl | rfl
  · exact P.silent q h
  · exact Q.quiet₀
  · exact Q.quiet₁

theorem keep : P.sites.enlarged ⊆ S.sites := by
  rintro q (h | h | h)
  · exact h.symm ▸ S.includes Q.used₀
  · exact h.symm ▸ S.includes Q.used₁
  · exact P.sub h

theorem finite : P.sites.enlarged.Finite := by
  let _ := S.finite
  exact S.sites.toFinite.subset P.keep

theorem omitted (q : Nat.Primes) (h : q ∈ S.sites) (ho : q ∉ P.sites.enlarged) :
    Quiet E p q :=
  P.oldOmitted q h (fun he => ho (P.sites.keep he))

theorem good (q : Nat.Primes) (ho : q ∉ P.sites.enlarged) : Ramification.Good E q :=
  P.oldGood q (fun h => ho (P.sites.keep h))

theorem fixed (v : P.sites.enlarged) (hv : v ∉ P.sites.stage.prior)
    (h₀ : v ≠ P.sites.marks.q₀) (h₁ : v ≠ P.sites.marks.q₁) (i : I) :
    S.changeBy i (.ofMul (Prime.loc point S.sites v.val (North.frob v.val))) = 0 :=
  by
  have h := P.sites.stage.retained v hv h₀ h₁
  rcases h with ⟨_,hn⟩|h
  · exact (unchanged _ _).mp (S.fixed (Prime.old P.keep v) hn (North.frob v.val)) i
  exact (hv ((sitesWithin_mem P.previous (P.contains.trans P.sites.keep) v).mpr h)).elim

end Cut
end RetainedSites.Pair
end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.support_eq
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.sites
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.fixed
