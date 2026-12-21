import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness

/-!
# Boundary intersections in the split residual comparison

The two spaces are the actual conditions W at the fixed places and
J ⊕ Jᵒ from the global images on the two lines. The pairing is the
symmetric hyperbolic form. See §§6–7 of the split residual note.
No global duality, sampling or local arithmetic is assumed to be formalized.
-/

namespace ECPoints.SplitBoundary

open Module Submodule LinearMap

variable {𝕜 H : Type*} [Field 𝕜] [AddCommGroup H] [Module 𝕜 H]

local notation "Hᵛ" => Module.Dual 𝕜 H

/-- Equality with the orthogonal complement under the split pairing. -/
def SelfDual (W : Submodule 𝕜 (H × Hᵛ)) : Prop :=
  ∀ (x : H) (f : Hᵛ), (x, f) ∈ W ↔ ∀ (y : H) (g : Hᵛ), (y, g) ∈ W → f y + g x = 0

/-- Projection of the local condition to the first line. -/
noncomputable def first (W : Submodule 𝕜 (H × Hᵛ)) : Submodule 𝕜 H :=
  W.map (LinearMap.fst 𝕜 H Hᵛ)

/-- The intersection contributing to the generator count. -/
noncomputable def boundary (W : Submodule 𝕜 (H × Hᵛ)) (J : Submodule 𝕜 H) :=
  W ⊓ J.prod J.dualAnnihilator

variable (W : Submodule 𝕜 (H × Module.Dual 𝕜 H)) (J : Submodule 𝕜 H)

lemma mem_first (x : H) : x ∈ first W ↔ ∃ f : Hᵛ, (x, f) ∈ W := by
  constructor
  · rintro ⟨⟨y, f⟩, hy, rfl⟩
    exact ⟨f, hy⟩
  · rintro ⟨f, hf⟩
    exact ⟨(x, f), hf, rfl⟩

lemma vertical (hW : SelfDual W) (f : Hᵛ) :
    (0, f) ∈ W ↔ f ∈ (first W).dualAnnihilator := by
  rw [hW, Submodule.mem_dualAnnihilator]
  constructor
  · intro h y hy
    obtain ⟨g, hg⟩ := (mem_first W y).mp hy
    simpa using h y g hg
  · intro h y g hg
    simpa using h y ((mem_first W y).mpr ⟨g, hg⟩)

lemma vertical_boundary (hW : SelfDual W) (f : Hᵛ) :
    (0, f) ∈ boundary W J ↔ f ∈ (J ⊔ first W).dualAnnihilator := by
  simp only [boundary, Submodule.mem_inf, Submodule.mem_prod, vertical W hW,
    Submodule.zero_mem, true_and, Submodule.dualAnnihilator_sup_eq]
  exact and_comm

/-- The first-coordinate image is the radical of the induced pairing on
J ∩ first W. A lift can be adjusted by any functional killing first W. -/
theorem mem_radical (hW : SelfDual W) (x : H) :
    x ∈ first (boundary W J) ↔
      x ∈ J ∧ ∃ f : Hᵛ, (x, f) ∈ W ∧ ∀ y ∈ J ⊓ first W, f y = 0 := by
  rw [mem_first]
  constructor
  · rintro ⟨f, hWf, hJ, hf⟩
    exact ⟨hJ, f, hWf, fun y hy => (Submodule.mem_dualAnnihilator f).mp hf y hy.1⟩
  · rintro ⟨hx, f, hf, hzero⟩
    have ha : f ∈ (J ⊓ first W).dualAnnihilator :=
      (Submodule.mem_dualAnnihilator _).mpr hzero
    rw [Subspace.dualAnnihilator_inf_eq, Submodule.mem_sup] at ha
    obtain ⟨g, hg, h, hh, rfl⟩ := ha
    have hd := W.sub_mem hf ((vertical W hW h).mpr hh)
    refine ⟨g, ?_, hx, hg⟩
    simpa using hd

private lemma rank_on_subspace {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] (S : Submodule 𝕜 V) (g : V →ₗ[𝕜] H) :
    finrank 𝕜 (S.map g) + finrank 𝕜 (S ⊓ LinearMap.ker g : Submodule 𝕜 V) =
      finrank 𝕜 S := by
  have h := (g.comp S.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq S, Submodule.map_comap_subtype] at h
  exact h

theorem dimension [FiniteDimensional 𝕜 H] (hW : SelfDual W) :
    finrank 𝕜 (boundary W J) = finrank 𝕜 (first (boundary W J)) +
      (finrank 𝕜 H - finrank 𝕜 (J ⊔ first W : Submodule 𝕜 H)) := by
  let f := LinearMap.fst 𝕜 H Hᵛ
  let i := LinearMap.inr 𝕜 H Hᵛ
  let S := boundary W J
  have hk : S ⊓ LinearMap.ker f = (J ⊔ first W).dualAnnihilator.map i := by
    ext ⟨x, g⟩
    constructor
    · rintro ⟨hg, hx⟩
      have hz : x = 0 := hx
      subst x
      exact ⟨g, (vertical_boundary W J hW g).mp hg, rfl⟩
    · rintro ⟨y, hy, heq⟩
      rw [← heq]
      exact ⟨(vertical_boundary W J hW y).mpr hy, rfl⟩
  have h := rank_on_subspace S f
  rw [hk,
    ← (Submodule.equivMapOfInjective i LinearMap.inr_injective _).finrank_eq] at h
  have hv := Subspace.finrank_add_finrank_dualAnnihilator_eq (J ⊔ first W)
  change finrank 𝕜 S = finrank 𝕜 (S.map f) + _
  omega

/-- The boundary intersection vanishes exactly when the two projections
span H and the induced pairing is nondegenerate on their intersection. -/
theorem zero_criterion (hW : SelfDual W) :
    boundary W J = ⊥ ↔ J ⊔ first W = ⊤ ∧
      ∀ x ∈ J, ∀ f : Hᵛ, (x, f) ∈ W → (∀ y ∈ J ⊓ first W, f y = 0) → x = 0 := by
  constructor
  · intro h
    constructor
    · apply Submodule.dualAnnihilator_eq_bot_iff.mp
      apply eq_bot_iff.mpr
      intro f hf
      have hg := (vertical_boundary W J hW f).mpr hf
      rw [h, Submodule.mem_bot] at hg
      exact congrArg Prod.snd hg
    · intro x hx f hf hzero
      have hm := (mem_radical W J hW x).mpr ⟨hx, f, hf, hzero⟩
      simpa [h, first] using hm
  · rintro ⟨htop, hrad⟩
    apply eq_bot_iff.mpr
    rintro ⟨x, f⟩ hx
    have hz : x = 0 := hrad x hx.2.1 f hx.1 fun y hy =>
      (Submodule.mem_dualAnnihilator f).mp hx.2.2 y hy.1
    subst x
    have hf := (vertical_boundary W J hW f).mp hx
    rw [Submodule.dualAnnihilator_eq_bot_iff.mpr htop, Submodule.mem_bot] at hf
    rw [hf]
    rfl

variable [FiniteDimensional 𝕜 H] [NeZero (2 : 𝕜)]

/-- If the two projected dimensions add up to at most n + 1, a zero
intersection forces complementary projections. In the borderline case
a one-dimensional alternating form always has a nonzero radical. -/
theorem zero_iff_small_sum (hW : SelfDual W)
    (hsize : finrank 𝕜 J + finrank 𝕜 (first W) ≤ finrank 𝕜 H + 1) :
    boundary W J = ⊥ ↔ J ⊔ first W = ⊤ ∧
      finrank 𝕜 J + finrank 𝕜 (first W) = finrank 𝕜 H := by
  rw [zero_criterion W J hW]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq J (first W)
  constructor
  · rintro ⟨htop, hrad⟩
    refine ⟨htop, ?_⟩
    rw [htop, finrank_top] at hdim
    by_contra h
    have hone : finrank 𝕜 (J ⊓ first W : Submodule 𝕜 H) = 1 := by omega
    obtain ⟨x, hx, hspan⟩ := finrank_eq_one_iff'.mp hone
    obtain ⟨f, hf⟩ := (mem_first W x).mp x.property.2
    have halt : f x = 0 := by
      have hzero : (2 : 𝕜) * f x = 0 := by
        rw [two_mul]
        exact (hW x f).mp hf x f hf
      exact (mul_eq_zero.mp hzero).resolve_left (NeZero.ne 2)
    apply hx
    apply Subtype.ext
    apply hrad x x.property.1 f hf
    intro y hy
    obtain ⟨c, hcy⟩ := hspan ⟨y, hy⟩
    have he : c • (x : H) = y := congrArg Subtype.val hcy
    rw [← he, map_smul, halt, smul_zero]
  · rintro ⟨htop, hsize'⟩
    refine ⟨htop, ?_⟩
    rw [htop, finrank_top] at hdim
    have hempty : J ⊓ first W = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    intro x hx f hf _
    have hx' : x ∈ J ⊓ first W := ⟨hx, (mem_first W x).mpr ⟨f, hf⟩⟩
    rwa [hempty, Submodule.mem_bot] at hx'

/-- The case n = t + 1 includes n = 3, t = 2 for the curve 275.b2.
The model dimension vanishes exactly when both strict spaces vanish,
the first projection has dimension t and J complements it. -/
theorem split_zero (hW : SelfDual W) (r s t : ℕ)
    (hn : finrank 𝕜 H = t + 1)
    (hs : s + finrank 𝕜 H = r + t + finrank 𝕜 J) :
    r + s + finrank 𝕜 (boundary W J) = 0 ↔
      r = 0 ∧ s = 0 ∧ finrank 𝕜 (first W) = t ∧ J ⊔ first W = ⊤ := by
  by_cases h : r = 0 ∧ s = 0
  · have hle := Submodule.finrank_le (first W)
    have hsize : finrank 𝕜 J + finrank 𝕜 (first W) ≤ finrank 𝕜 H + 1 := by omega
    rw [h.1, h.2, zero_add, zero_add, Submodule.finrank_eq_zero,
      zero_iff_small_sum W J hW hsize]
    have he : finrank 𝕜 J + finrank 𝕜 (first W) = finrank 𝕜 H ↔
        finrank 𝕜 (first W) = t := by omega
    simp only [he, true_and]
    exact and_comm
  · omega

/-- Over a finite field the n=t+1 formula gives exactly |𝕜|^t admissible
lines when the local image has dimension t, and none otherwise. -/
theorem split_zero_count [Finite 𝕜] (hW : SelfDual W) (t : ℕ)
    (hn : finrank 𝕜 H = t + 1) :
    Nat.card {B : Submodule 𝕜 H // finrank 𝕜 B = 1 ∧ boundary W B = ⊥} =
      if finrank 𝕜 (first W) = t then (Nat.card 𝕜) ^ t else 0 := by
  classical
  let Z := first W
  let Good := {B : Submodule 𝕜 H // finrank 𝕜 B = 1 ∧ boundary W B = ⊥}
  have htest (B : Submodule 𝕜 H) (hB : finrank 𝕜 B = 1) :
      boundary W B = ⊥ ↔ finrank 𝕜 Z = t ∧ B ⊔ Z = ⊤ := by
    simpa [Z, Submodule.finrank_eq_zero] using
      split_zero W B hW 0 0 t hn (by omega)
  split_ifs with hz
  · change finrank 𝕜 Z = t at hz
    have hlt : Z < ⊤ := lt_top_iff_ne_top.mpr fun he => by
      rw [he, finrank_top] at hz
      omega
    obtain ⟨u, -, hu⟩ := SetLike.exists_of_lt hlt
    have hout (z : Z) : u - z.val ∉ Z := fun h => hu (by
      simpa using Z.add_mem h z.property)
    let line (z : Z) := Submodule.span 𝕜 {u - z.val}
    have hdim (z : Z) : finrank 𝕜 (line z) = 1 :=
      finrank_span_singleton fun he => hout z (by rw [he]; exact Z.zero_mem)
    have hsup (z : Z) : line z ⊔ Z = ⊤ := by
      have hlt' : Z < line z ⊔ Z := lt_of_le_of_ne le_sup_right fun he =>
        hout z (he.ge ((show line z ≤ line z ⊔ Z from le_sup_left) (Submodule.mem_span_singleton_self _)))
      have h₁ := Submodule.finrank_lt_finrank_of_lt hlt'
      have h₂ := Submodule.finrank_le (line z ⊔ Z)
      exact Submodule.eq_top_of_finrank_eq (by omega)
    let f : Z → Good := fun z =>
      ⟨line z, hdim z, (htest _ (hdim z)).mpr ⟨hz, hsup z⟩⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro z w hzw
        have he : line z = line w := congrArg Subtype.val hzw
        have hm : u - w.val ∈ line z := he.ge (Submodule.mem_span_singleton_self _)
        have hdiff : w.val - z.val ∈ line z := by
          simpa using (line z).sub_mem (Submodule.mem_span_singleton_self _) hm
        have hdim' := Submodule.finrank_sup_add_finrank_inf_eq (line z) Z
        rw [hsup, finrank_top, hdim] at hdim'
        have hzero : line z ⊓ Z = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        have hmem : w.val - z.val ∈ line z ⊓ Z :=
          ⟨hdiff, Z.sub_mem w.property z.property⟩
        rw [hzero, Submodule.mem_bot, sub_eq_zero] at hmem
        exact Subtype.ext hmem.symm
      · rintro ⟨B, hdimB, hW'⟩
        have htop := ((htest B hdimB).mp hW').2
        obtain ⟨v, hv, z, hz', huv⟩ := (Submodule.sup_eq_top_iff B Z).mp htop u
        refine ⟨⟨z, hz'⟩, Subtype.ext ?_⟩
        change line ⟨z, hz'⟩ = B
        apply Submodule.eq_of_le_of_finrank_eq _ ((hdim _).trans hdimB.symm)
        apply (Submodule.span_singleton_le_iff_mem _ B).mpr
        change u - z ∈ B
        rw [huv, add_sub_cancel_right]
        exact hv
    change Nat.card Good = _
    rw [← Nat.card_congr (Equiv.ofBijective f hbij),
      Module.natCard_eq_pow_finrank (K := 𝕜), hz]
  · apply Nat.card_eq_zero.mpr
    left
    exact ⟨fun B => hz ((htest B.val B.property.1).mp B.property.2).1⟩

end ECPoints.SplitBoundary
