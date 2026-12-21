import Bridge.HaarFiniteElementary

/-!
# Cancellation from elementary residue coefficients

The arithmetic input is a list of explicitly named residue shapes for each
positive order below the precision. No choice of lifts or characters is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite

open Filter
open ECPoints.Statement
open scoped Classical

variable {p : Nat.Primes} {k d m j l : ℕ} {X : Type*}

/-- One coefficient identity per upper off-diagonal position and one per
diagonal position in odd degrees, with arbitrary reindexings of the bits. -/
def ElementaryArrays (l : ℕ) (code : X → SkewHermMod p k d m) : Prop :=
  ∀ j, 1 ≤ j → ∀ hj : j < m,
    (∀ i r : Fin d, i < r → RealizesShape hj l code (pairShape p j i r)) ∧
    (Odd j → ∀ i : Fin d, RealizesShape hj l code (Matrix.single i i 1))

theorem elementaryArrays_of_low_precision (hm : m ≤ 1) (l : ℕ)
    (code : X → SkewHermMod p k d m) : ElementaryArrays l code := by
  intro j hpos hj
  omega

theorem elementaryArrays_of_zero_dimension (l : ℕ)
    (code : X → SkewHermMod p k 0 m) : ElementaryArrays l code := by
  intro j _ hj
  exact ⟨fun i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩

theorem Leading.zero (p : Nat.Primes) (k d : ℕ) (hj : j < m) :
    Leading hj (0 : SkewHermMod p k d m) 0 := by
  refine ⟨0, by rw [map_zero, smul_zero], ?_⟩
  ext i r
  simp

/-- Leading coefficients of classes in the kernel of the character. -/
def invisibleShapes (hj : j < m) (ψ : AddChar (SkewHermMod p k d m) ℂ) :
    AddSubgroup (ResidualMatrix p d) where
  carrier := {A | ∃ x, Leading hj x A ∧ ψ x = 1}
  zero_mem' := ⟨0, Leading.zero p k d hj, ψ.map_zero_eq_one⟩
  add_mem' := by
    rintro A B ⟨x, hx, hψx⟩ ⟨y, hy, hψy⟩
    exact ⟨x + y, hx.add hy, by rw [AddChar.map_add_eq_mul, hψx, hψy, one_mul]⟩
  neg_mem' := by
    rintro A ⟨x, hx, hψx⟩
    exact ⟨-x, by simpa using (Leading.zero p k d hj).sub hx,
      by rw [AddChar.map_neg_eq_inv, hψx, inv_one]⟩

/-- A nontrivial character detects one of the realized elementary shapes
at its final visible layer. -/
theorem ElementaryArrays.hasArray {code : X → SkewHermMod p k d m}
    (h : ElementaryArrays l code) (hp : 3 ≤ p.val)
    (ψ : AddChar (SkewHermMod p k d m) ℂ) (hψ : ψ ≠ 0) :
    HasArray m l ψ code := by
  obtain ⟨j, hpos, hj, hne, hk⟩ := quotient_last_visible p k d m ψ hψ
  obtain ⟨hpair, hdiag⟩ := h j hpos hj
  by_contra hno
  have hinv (V : ResidualMatrix p d) (hs : Shape j V) (hr : RealizesShape hj l code V) :
      V ∈ invisibleShapes hj ψ := by
    obtain ⟨x, hx⟩ := exists_class_of_shape hp k hpos hj V hs
    refine ⟨x, hx, ?_⟩
    by_contra hxψ
    exact hno (hr.hasArray hpos hx ψ hxψ hk)
  apply hne
  intro v hv
  obtain ⟨A, hA⟩ := exists_leading hj v hv
  have hh := hA.shape.mem_of_elementary hp (invisibleShapes hj ψ)
    (fun i r hi => hinv _ (pairShape_shape p j i r) (hpair i r hi))
    (fun ho i => hinv _ (diagonal_shape p ho i) (hdiag ho i))
  obtain ⟨y, hy, hyψ⟩ := hh
  have hkill : ψ (v - y) = 1 := hk ((hA.eq_iff hy).mp rfl)
  change ψ v = 1
  rw [← sub_add_cancel v y, AddChar.map_add_eq_mul, hkill, hyψ, one_mul]

/-- One column cutoff suffices for all elementary arrays on the quotient. -/
theorem quotient_cancellation_of_elementary (hp : 3 ≤ p.val) (k d m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ (B : Type) [Fintype B] (code : B → SkewHermMod p k d m),
      ElementaryArrays l code →
      ∀ ψ : AddChar (SkewHermMod p k d m) ℂ, ψ ≠ 0 →
        ‖∑ b, ψ (code b)‖ ≤ (Fintype.card B : ℝ) * ε := by
  let : Fintype (SkewHermMod p k d m) := (quotientCodes p k d m).finite
  filter_upwards [arrays_eventually_small (SkewHermMod p k d m) m hε] with l hl
  intro B _ code hs ψ hψ
  exact (hs.hasArray hp ψ hψ).sum_le hl

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.elementaryArrays_of_low_precision
#print axioms ECPoints.Conductor.HaarFinite.elementaryArrays_of_zero_dimension
#print axioms ECPoints.Conductor.HaarFinite.ElementaryArrays.hasArray
#print axioms ECPoints.Conductor.HaarFinite.quotient_cancellation_of_elementary
