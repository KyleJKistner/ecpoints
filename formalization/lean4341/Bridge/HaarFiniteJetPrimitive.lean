import Bridge.HaarFiniteJetRetained
import Bridge.HaarFiniteJetTame

/-!
# Full projected pairs and the retained old diagram

The split congruence is a consequence of the nonzero residue inertia.
No separate choice of a normalized tame generator is required.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Global.NorthBridge
open scoped Classical

variable {p a b : Nat.Primes} {k : ℕ} {I T : Type}
    {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k} {φ : ProfileChar p k}

def reducedCharacter (φ : ProfileChar p k) : GQ →* Multiplicative (ZMod p.val) :=
  (AddMonoidHom.toMultiplicative (ZMod.castHom (dvd_pow_self p.val (Nat.succ_ne_zero k))
    (ZMod p.val)).toAddMonoidHom).comp φ

theorem reducedCharacter_lc (h : IsLocallyConstant φ) : IsLocallyConstant (reducedCharacter φ) :=
  h.comp (AddMonoidHom.toMultiplicative (ZMod.castHom (dvd_pow_self p.val (Nat.succ_ne_zero k))
    (ZMod p.val)).toAddMonoidHom)

theorem reduced_one (g : GQ) (h : φ g = 1) : reducedCharacter φ g = 1 := by
  rw [reducedCharacter, MonoidHom.comp_apply, h, map_one]

structure PrimitivePair (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (φ : ProfileChar p k) (a b : Nat.Primes) : Prop where
  distinct : a ≠ b
  quiet₀ : Quiet E p a
  quiet₁ : Quiet E p b
  lc : IsLocallyConstant φ
  active₀ : ∃ i ∈ inertia a, reducedCharacter φ (loc a i) ≠ 1
  active₁ : ∃ i ∈ inertia b, reducedCharacter φ (loc b i) ≠ 1
  away : ∀ v, v ≠ a → v ≠ b → ∀ g ∈ inertia v, φ (loc v g) = 1

namespace PrimitivePair
variable (H : PrimitivePair E φ a b)

include H in
theorem used₀ : IsRamifiedAt a φ := by
  obtain ⟨i, hi, hn⟩ := H.active₀
  exact ⟨i, hi, fun h => hn (reduced_one _ h)⟩

include H in
theorem used₁ : IsRamifiedAt b φ := by
  obtain ⟨i, hi, hn⟩ := H.active₁
  exact ⟨i, hi, fun h => hn (reduced_one _ h)⟩

include H in
theorem split₀ : p.val ∣ a.val - 1 :=
  tame_split H.quiet₀.away _ (reducedCharacter_lc H.lc) H.active₀

include H in
theorem split₁ : p.val ∣ b.val - 1 :=
  tame_split H.quiet₁.away _ (reducedCharacter_lc H.lc) H.active₁

include H in
theorem ramified_iff (q : Nat.Primes) : IsRamifiedAt q φ ↔ q = a ∨ q = b := by
  constructor
  · rintro ⟨i, hi, hn⟩
    by_cases h : q = a
    · exact Or.inl h
    · exact Or.inr (Classical.byContradiction fun h' => hn (H.away q h h' i hi))
  · rintro (rfl | rfl)
    · exact H.used₀
    · exact H.used₁

end PrimitivePair

variable (S : SwitchSource E χ δ) (u : T → I) [Fintype T]
    (left right : I → Nat.Primes)

def earlierPrimes : Finset Nat.Primes :=
  Finset.univ.image (left ∘ u) ∪ Finset.univ.image (right ∘ u)

theorem earlierPrimes_mem (q : Nat.Primes) :
    q ∈ earlierPrimes u left right ↔ ∃ i, q = left (u i) ∨ q = right (u i) := by
  simp only [earlierPrimes, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, Function.comp_apply, exists_or, eq_comm]

variable (aux : S.Auxiliary)
    (prior : ∀ i, PrimitivePair E (δ (u i)) (left (u i)) (right (u i)))

def pairedSites : RetainedSites S where
  aux := aux
  previous := earlierPrimes u left right
  used := by
    intro q hq
    obtain ⟨i, h⟩ := (earlierPrimes_mem u left right q).mp hq
    exact Or.inr (Or.inr ⟨u i, ((prior i).ramified_iff q).mpr h⟩)
  silent := by
    intro q hq
    obtain ⟨i, rfl | rfl⟩ := (earlierPrimes_mem u left right q).mp hq
    · exact (prior i).quiet₀
    · exact (prior i).quiet₁
  split := by
    intro q hq
    obtain ⟨i, rfl | rfl⟩ := (earlierPrimes_mem u left right q).mp hq
    · exact (prior i).split₀
    · exact (prior i).split₁

def pairedStep (j : I) (h : PrimitivePair E (δ j) (left j) (right j))
    (fresh₀ : left j ∉ earlierPrimes u left right)
    (fresh₁ : right j ∉ earlierPrimes u left right) :
    (pairedSites S u left right aux prior).Pair where
  left := left j
  right := right j
  distinct := h.distinct
  used₀ := Or.inr (Or.inr ⟨j, h.used₀⟩)
  used₁ := Or.inr (Or.inr ⟨j, h.used₁⟩)
  quiet₀ := h.quiet₀
  quiet₁ := h.quiet₁
  fresh₀ := fresh₀
  fresh₁ := fresh₁
  split₀ := h.split₀
  split₁ := h.split₁

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.PrimitivePair.ramified_iff
#print axioms ECPoints.Conductor.HaarFinite.pairedSites
#print axioms ECPoints.Conductor.HaarFinite.pairedStep
