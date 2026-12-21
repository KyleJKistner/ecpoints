import Bridge.HaarFiniteJetAux
import Bridge.HaarFiniteJetSites

/-!
# Keeping a finite arithmetic prefix inside the full source

Before the current pair is added the sites consist of nonsilent
places, two fixed auxiliary marks and the earlier pair primes.
Every other place may be excised as quiet.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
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


open ECPoints.Global.Prime.Excision Marked.FieldModel

structure RetainedSites (S : SwitchSource E χ δ) where
  aux : S.Auxiliary
  previous : Finset Nat.Primes
  used : ∀ q ∈ previous, q ∈ characterSupport E χ δ
  silent : ∀ q ∈ previous, Quiet E p q
  split : ∀ q ∈ previous, p.val ∣ q.val - 1

namespace RetainedSites
variable {S : SwitchSource E χ δ} (B : RetainedSites S)

def support : Set Nat.Primes :=
  {q | (q ∈ S.sites ∧ ¬Quiet E p q) ∨ q ∈ markedSet S.marks ∨ q ∈ B.previous}

theorem contains : (↑B.previous : Set Nat.Primes) ⊆ B.support :=
  fun _ h => Or.inr (Or.inr h)

theorem keep : B.support ⊆ S.sites := by
  rintro q (h | h | h)
  · exact h.1
  · rcases h with rfl | h
    · exact S.marks.q₀.property
    · exact (show q = S.marks.q₁.val from h).symm ▸ S.marks.q₁.property
  · exact S.includes (B.used q h)

theorem finite : B.support.Finite := by
  let _ := S.finite
  exact S.sites.toFinite.subset B.keep

theorem prime : p ∈ B.support :=
  Or.inl ⟨S.prime, fun h => h.away rfl⟩

def marks : Prime.Marks B.support :=
  ⟨⟨S.marks.q₀.val, Or.inr (Or.inl (Or.inl rfl))⟩,
   ⟨S.marks.q₁.val, Or.inr (Or.inl (Or.inr rfl))⟩,
   fun he => S.marks.distinct (Subtype.ext (congrArg (fun z : B.support => z.val) he))⟩

theorem omitted (q : Nat.Primes) (h : q ∈ S.sites) (ho : q ∉ B.support) :
    Quiet E p q :=
  Classical.byContradiction fun hn => ho (Or.inl ⟨h, hn⟩)

theorem good (q : Nat.Primes) (ho : q ∉ B.support) :
    Ramification.Good E q := by
  by_cases h : q ∈ S.sites
  · exact (B.omitted q h ho).good
  · exact S.good q h

theorem fresh (q : Nat.Primes) (hq : q ∈ characterSupport E χ δ)
    (quiet : Quiet E p q) (new : q ∉ B.previous) : q ∉ B.support := by
  rintro (h | h | h)
  · exact h.2 quiet
  · exact B.aux.fresh q h hq
  · exact new h

theorem fixed (q : Nat.Primes) (hq : q ∈ B.support) (ho : q ∉ B.previous) (i : I) :
    S.changeBy i (.ofMul (Prime.loc point S.sites q (North.frob q))) = 0 := by
  rcases hq with ⟨hs, hn⟩ | h | h
  · exact (unchanged _ _).mp (S.fixed ⟨q, hs⟩ hn (North.frob q)) i
  · exact S.auxiliary_zero B.aux q h i
  · exact (ho h).elim

structure Pair (B : RetainedSites S) where
  left : Nat.Primes
  right : Nat.Primes
  distinct : left ≠ right
  used₀ : left ∈ characterSupport E χ δ
  used₁ : right ∈ characterSupport E χ δ
  quiet₀ : Quiet E p left
  quiet₁ : Quiet E p right
  fresh₀ : left ∉ B.previous
  fresh₁ : right ∉ B.previous
  split₀ : p.val ∣ left.val - 1
  split₁ : p.val ∣ right.val - 1

namespace Pair
variable {B} (Q : Pair B)

def sites : JetSites p where
  earlier := B.support
  aux := B.marks
  hp := B.prime
  previous := B.previous
  contains := B.contains
  left := Q.left
  right := Q.right
  distinct := Q.distinct
  fresh₀ := B.fresh _ Q.used₀ Q.quiet₀ Q.fresh₀
  fresh₁ := B.fresh _ Q.used₁ Q.quiet₁ Q.fresh₁
  split := by
    rintro q (h | rfl | rfl)
    · exact B.split q h
    · exact Q.split₀
    · exact Q.split₁

theorem quiet (q : Nat.Primes)
    (hq : q ∈ Q.sites.previous ∨ q = Q.sites.left ∨ q = Q.sites.right) : Quiet E p q := by
  rcases hq with h | rfl | rfl
  · exact B.silent q h
  · exact Q.quiet₀
  · exact Q.quiet₁

theorem keep : Q.sites.enlarged ⊆ S.sites := by
  rintro q (h | h | h)
  · exact h.symm ▸ S.includes Q.used₀
  · exact h.symm ▸ S.includes Q.used₁
  · exact B.keep h

theorem finite : Q.sites.enlarged.Finite := by
  let _ := S.finite
  exact S.sites.toFinite.subset Q.keep

theorem omitted (q : Nat.Primes) (h : q ∈ S.sites) (ho : q ∉ Q.sites.enlarged) :
    Quiet E p q :=
  B.omitted q h (fun he => ho (Q.sites.keep he))

theorem good (q : Nat.Primes) (ho : q ∉ Q.sites.enlarged) : Ramification.Good E q :=
  B.good q (fun h => ho (Q.sites.keep h))

theorem fixed (v : Q.sites.enlarged) (hv : v ∉ Q.sites.stage.prior)
    (h₀ : v ≠ Q.sites.marks.q₀) (h₁ : v ≠ Q.sites.marks.q₁) (i : I) :
    S.changeBy i (.ofMul (Prime.loc point S.sites v.val (North.frob v.val))) = 0 :=
  B.fixed v.val (Q.sites.stage.retained v hv h₀ h₁)
    (fun h => hv ((sitesWithin_mem Q.sites.previous
      (Q.sites.contains.trans Q.sites.keep) v).mpr h)) i

end Pair
end RetainedSites
end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.sites
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.fixed
