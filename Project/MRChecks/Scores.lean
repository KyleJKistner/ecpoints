import MRChecks.Ramified
import MRChecks.Sizes

/-!
# The lattice score inequality

Apply the fixed-point calculation to the diagonal and difference maps on
the three quotient modules. The last map on fixed points can fail to
be surjective. At the middle term the fixed order is the product of
the two individual orders.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Scores
open MRChecks.Ramified

variable (G : Type) [Group G] {A B C : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [DistribMulAction G A] [DistribMulAction G B] [DistribMulAction G C]
    (i : A →+ B) (d : B →+ C)
    (ei : ∀ (g : G) (a : A), i (g • a) = g • i a)
    (ed : ∀ (g : G) (b : B), d (g • b) = g • d b)
    (inj : Function.Injective i) (exactness : d.ker = i.range)

include inj exactness in
theorem middle :
    (onFixed G d ed).ker = (onFixed G i ei).range := by
  ext b
  constructor
  · intro hb
    have mem : b.val ∈ i.range := exactness ▸ show d b.val = 0 from
      congrArg Subtype.val (show onFixed G d ed b = 0 from hb)
    obtain ⟨a,ha⟩ := mem
    have fa : a ∈ fixed G A := by
      apply (fixed_iff G _).mpr
      intro g
      apply inj
      rw [ei,ha,(fixed_iff G _).mp b.property g]
    exact ⟨⟨a,fa⟩,Subtype.ext ha⟩
  · rintro ⟨a,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    apply Subtype.ext
    change i a.val ∈ d.ker
    rw [exactness]
    exact ⟨a.val,rfl⟩

include inj exactness ei ed in
theorem order [Finite (fixed G A)] [Finite (fixed G C)] :
    Nat.card (fixed G B) ≤ Nat.card (fixed G A) * Nat.card (fixed G C) := by
  rw [Residual.count_map (onFixed G d ed),middle G i d ei ed inj exactness,mul_comm]
  exact Nat.mul_le_mul (Sizes.ran _) (Nat.card_le_card_of_injective
    (fun x : (onFixed G d ed).range => x.val) Subtype.val_injective)

include inj exactness ei ed in
theorem inequality [Finite (fixed G A)] [Finite (fixed G C)] {p r s t u : ℕ}
    (hp : 1 < p) (meet : Nat.card (fixed G A) = p^r)
    (pair : Nat.card (fixed G B) = p^s * p^t)
    (join : Nat.card (fixed G C) = p^u) :
    s+t ≤ r+u := by
  apply (Nat.pow_le_pow_iff_right hp).mp
  rw [pow_add,pow_add,← meet,← pair,← join]
  exact order G i d ei ed inj exactness

end MRChecks.Scores
#print axioms MRChecks.Scores.inequality
