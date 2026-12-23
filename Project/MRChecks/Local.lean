import MRChecks.Cochains
import Mathlib.Data.Finset.Powerset

/-!
# Local terms of the punctured box

The statements below keep the hypotheses coming from Selmer theory
explicit. They verify the square-free coefficient extraction and
the algebra of the remaining precision loss modulo coboundaries.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Local

open Finset MRChecks.Cochains

section top
variable {ι M N A : Type} [DecidableEq ι]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup A]

/-- Coefficient of the square-free monomial of support J in a paired product. -/
def top (B : M →+ N →+ A) (J : Finset ι) (X : Finset ι → M) (Y : Finset ι → N) : A :=
  ∑ H ∈ J.powerset, B (X H) (Y (J \ H))

/-- At an old varying prime only the term complementary to its singleton
survives. In this formula Y is the already acted-on second argument. -/
theorem old_term (B : M →+ N →+ A) (J : Finset ι) (i : ι) (hi : i ∈ J)
    (X : Finset ι → M) (Y : Finset ι → N)
    (hx : ∀ H ⊆ J, i ∉ H → H ≠ J.erase i → X H = 0)
    (hy : ∀ H ⊆ J, i ∉ H → Y H = 0) :
    top B J X Y = B (X (J.erase i)) (Y {i}) := by
  unfold top
  rw [Finset.sum_eq_single_of_mem (J.erase i) (mem_powerset.mpr (erase_subset _ _)),
      sdiff_erase_self hi]
  intro H hH hn
  by_cases hh : i ∈ H
  · rw [hy _ sdiff_subset (by simp [hh]), map_zero]
  · rw [hx _ (mem_powerset.mp hH) hh hn, map_zero, AddMonoidHom.zero_apply]

/-- At the test prime only the term involving the entire old set can remain. -/
theorem test_term (B : M →+ N →+ A) (J : Finset ι)
    (X : Finset ι → M) (Y : Finset ι → N)
    (hy : ∀ H ⊆ J, H ≠ J → Y H = 0) :
    top B J X Y = B (X ∅) (Y J) := by
  unfold top
  rw [Finset.sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _)), sdiff_empty]
  intro H hH hn
  have ne : J \ H ≠ J := by
    intro he
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hn
    have hji := (mem_powerset.mp hH) hi
    have : i ∈ J \ H := he.symm ▸ hji
    exact (mem_sdiff.mp this).2 hi
  rw [hy _ sdiff_subset ne, map_zero]

/-- Character factors in direction i do not change a polynomial already
divisible by its variable, because the variable has square zero. -/
def twist (i : ι) (X : Finset ι → N) (a : N →+ N) (H : Finset ι) : N :=
  X H + if i ∈ H then a (X (H.erase i)) else 0

theorem twist_cancel (i : ι) (X : Finset ι → N) (a : N →+ N)
    (hx : ∀ H, i ∉ H → X H = 0) : twist i X a = X := by
  funext H
  simp [twist, hx (H.erase i) (notMem_erase _ _)]

end top

section correction
variable {G R M N A V W C : Type}
  [Group G] [CommRing R]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup A]
  [AddCommGroup V] [AddCommGroup W] [AddCommGroup C]
  [Module R M] [Module R N] [Module R A]
  [DistribMulAction G N] [DistribMulAction G W] [DistribMulAction G A]
  [DistribMulAction G C] [SMulCommClass G R N]

def IsBoundary (f : G → G → A) : Prop :=
  ∃ b : G → A, ∀ g h, f g h = d1 b g h

/-- Compatibility with the residual pairing after multiplication by the
last nonzero uniformizer power. The separate exponents are not identified. -/
theorem local_error (B : M →+ N →+ A) (b : V →+ W →+ C)
    (left : M →+ V) (right : N →+ W) (incl : C →+ A)
    (he : ∀ (g : G) w, right (g • w) = g • right w)
    (he' : ∀ (g : G) u, incl (g • u) = g • incl u)
    (t s : R)
    (hleft : ∀ x y, B (t • x) y = t • B x y)
    (hright : ∀ x y, B x (s • y) = s • B x y)
    (hpair : ∀ x y, (t*s) • B x y = incl (b (left x) (right y)))
    (δ a z : G → M) (y q : G → N) (Y u : G → W)
    (hd : ∀ g, δ g = a g + t • z g)
    (hy : ∀ g, y g = s • q g)
    (hr : ∀ g, right (q g) = Y g + u g)
    (hfinite : IsBoundary (cup B a y))
    (hunram : IsBoundary (cup b (fun g => left (z g)) u)) :
    IsBoundary (fun g h => cup B δ y g h - incl (cup b (fun w => left (z w)) Y g h)) := by
  obtain ⟨f, hf⟩ := hfinite
  obtain ⟨l, hl⟩ := hunram
  refine ⟨fun g => f g + incl (l g), ?_⟩
  intro g h
  have e : cup B δ y g h = cup B a y g h +
      incl (cup b (fun w => left (z w)) Y g h) +
      incl (cup b (fun w => left (z w)) u g h) := by
    unfold cup
    rw [hd, map_add, AddMonoidHom.add_apply, hy, smul_comm g s, hleft, hright (z g),
      ← mul_smul, hpair, he, hr, smul_add, map_add, map_add, add_assoc]
  dsimp only
  rw [e, hf, hl]
  simp only [d1, map_sub, map_add, smul_add, he']
  abel

end correction
end MRChecks.Local

#print axioms MRChecks.Local.old_term
#print axioms MRChecks.Local.test_term
#print axioms MRChecks.Local.twist_cancel
#print axioms MRChecks.Local.local_error
