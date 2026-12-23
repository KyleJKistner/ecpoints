import MRField.Release.ScoutRankBound

/-!
# A uniform one-sided replacement for the dimension formula in §4

The error depends on the finite residual action, the fixed set and
a chosen normal subgroup. It precedes every choice of moving places,
primal space and local conditions. The dual witnesses are actual
continuous crossed homomorphisms, detected on that subgroup and
independent modulo coboundaries.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Filter Topology Function Module
open scoped Classical

variable {B : IntermediateField ℚ ℂ} [NumberField B] {p : ℕ} [Fact p.Prime]
    {H : Type} [AddCommGroup H] [Module (ZMod p) H]
    (a : GK B →* H ≃ₗ[ZMod p] H)
local notation "k" => ZMod p
local notation "D" => Dual k H
local notation "χ₀" => tateLine B p
local notation "id₀" => MonoidHom.id (GK B)

variable (N : Subgroup (GK B)) (E : Set (FinPlace B)) {J : Finset Point}
    (C : ∀ v : J, Submodule (ZMod p) (localGal B v.val.2 → H))
    (W : Submodule (ZMod p) (GK B → Dual (ZMod p) H))

structure Witnesses (odd : 2 < p) : Prop extends Relaxed a N E J W where
  orthogonal : ∀ y ∈ W, ∀ v : J, ∀ f ∈ C v, localPairing v.val odd y f = 0

variable {N E C W} {odd : 2 < p}

theorem primitive (w : Witnesses a N E C W odd) {y : GK B → D} (hy : y ∈ W)
    (v : J) {f : localGal B v.val.2 → H} (hf : f ∈ C v)
    (hx : primal a (resK B v.val.2) f) :
    ∃ b : localGal B v.val.2 → k, LC₁ (𝓝) b ∧
      s1 ((tateLine B p).comp (resK B v.val.2)) b = product (resK B v.val.2) f y :=
  (zero_pair a v.val odd (w.crossed y hy) hx).mp (w.orthogonal y hy v f hf)

variable (N) [N.Normal] [FiniteDimensional (ZMod p) H]

theorem one_sided (odd : 2 < p) (op : IsOpen (N : Set (GK B)))
    (lc : IsLocallyConstant a) (he : E.Finite) :
    ∃ c₀ : ℕ, ∀ J : Finset Point, Set.InjOn (site B) J →
      ∀ (C : ∀ v : J, Submodule k (localGal B v.val.2 → H))
        (P : Submodule k (GK B → H)),
        (∀ v : J, FiniteDimensional k (C v)) → FiniteDimensional k P →
        (∀ x ∈ P, ∀ v : J, localize v.val x ∈ C v) →
        (∀ v : J, ∀ t : H, cob a v.val t ∈ C v) →
        (∀ x ∈ P, primal a id₀ x) → (∀ x ∈ P, quiet_outside E J x) →
      ∃ W : Submodule k (GK B → D), Witnesses a N E C W odd ∧
        (finrank k P : ℤ) - finrank k W ≤
          (∑ v : J, ((finrank k (C v) : ℤ) - finrank k H)) + c₀ := by
  have := fixed_finite a lc he
  obtain ⟨c,lo⟩ := classes a N op lc he
  refine ⟨finrank k (fixedSpace a E) + c,?_⟩
  intro J uniq C P fc fp useP boundaries glob out
  obtain ⟨W,w,prior⟩ := lo J uniq
  refine ⟨annihilator odd C W,
    ⟨keeps a odd C W w,fun y hy v f hf => zero_locally odd C W y hy v ⟨f,hf⟩⟩,?_⟩
  have h := rank_bound a odd C P W useP boundaries w uniq glob out c prior
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
    nsmul_eq_mul,← Nat.cast_sum,← Nat.cast_mul]
  omega

end MRScout.Residual
#print axioms MRScout.Residual.Witnesses
#print axioms MRScout.Residual.primitive
#print axioms MRScout.Residual.one_sided
