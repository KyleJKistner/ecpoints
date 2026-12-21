import Bridge.EquivariantIndex
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Invariants

/-!
# Equivariant maps from the regular local lattice

An additive map from ℤₚ to a vector space of characteristic p factors through
the residue field, even without a continuity assumption. On ℤ × (H → ℤₚ)
with H finite, equivariance leaves precisely an invariant vector (on the
trivial summand) and an arbitrary vector (at the group identity).
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ECPoints.Lattice.Regular
open Function

variable (p : ℕ) [Fact p.Prime] (H : Type)

/-- Underlying additive group of the local lattice. -/
abbrev domain := ℤ × (H → ℤ_[p])

/-- The additive group of the lattice has no p-torsion. -/
theorem no_torsion (x : domain p H) (hx : p • x = 0) : x = 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  apply Prod.ext
  · have h : p • x.1 = 0 := congrArg Prod.fst hx
    rw [nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hp)
  · funext k
    have h : p • x.2 k = 0 := congrArg (fun z : domain p H => z.2 k) hx
    rw [nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hp)

variable [Group H]

/-- Trivial action on the integer summand and left translation of functions. -/
def action : Action H (domain p H) where
  toFun h := Multiplicative.ofAdd
    { toFun := fun x => (x.1, fun t => x.2 (h⁻¹ * t))
      invFun := fun x => (x.1, fun t => x.2 (h * t))
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      map_add' := fun _ _ => rfl }
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro x
    change (x.1, fun t => x.2 (1⁻¹*t)) = x
    simp
  map_mul' := by
    intro h k
    apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro x
    change (x.1, fun t => x.2 ((h*k)⁻¹*t)) = (x.1, fun t => x.2 (k⁻¹*(h⁻¹*t)))
    simp [mul_assoc]

theorem action_apply (h : H) (x : domain p H) :
    (action p H h).toAdd x = (x.1, fun t => x.2 (h⁻¹ * t)) := rfl

open scoped Classical

variable {H} {W : Type} [AddCommGroup W] [Module (ZMod p) W]

/-- Additivity alone forces an additive map out of ℤₚ to factor modulo p. -/
theorem padic_eval (f : ℤ_[p] →+ W) (a : ℤ_[p]) :
    f a = PadicInt.toZMod a • f 1 := by
  have hd : (p : ℤ_[p]) ∣ a - (PadicInt.toZMod a).val := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast,
        ZMod.natCast_zmod_val, sub_self]
  obtain ⟨b,hb⟩ := hd
  have h : f (a - (PadicInt.toZMod a).val) = 0 := by
    rw [hb, ← nsmul_eq_mul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p),
        (ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl, zero_smul]
  rw [map_sub, sub_eq_zero] at h
  rw [h, ← nsmul_one, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

private def point (k : H) : ℤ_[p] →+ domain p H :=
  AddMonoidHom.mk' (fun a => (0, Pi.single k a)) (fun x y =>
    Prod.ext (zero_add 0).symm (Pi.single_add (f := fun _ => ℤ_[p]) k x y))

omit [Group H] in
private theorem point_apply (k : H) (a : ℤ_[p]) :
    point p k a = (0, Pi.single k a) := rfl

private theorem action_point (h : H) :
    (action p H h).toAdd (point p (1:H) 1) = point p h 1 := by
  refine Prod.ext rfl ?_
  funext k
  simp [action_apply, point_apply, Pi.single_apply, inv_mul_eq_one, eq_comm]

omit [Group H] in
private theorem eval_formula [Fintype H] (f : domain p H →+ W) (x : domain p H) :
    f x = x.1 • f (1,0) + ∑ k : H, PadicInt.toZMod (x.2 k) • f (point p k 1) := by
  have h : x.1 • ((1,0) : domain p H) + ∑ k : H, point p k (x.2 k) = x := by
    apply Prod.ext
    · simp [Prod.fst_sum, point_apply]
    · funext k
      simp [Prod.snd_sum, point_apply, Finset.sum_apply, Pi.single_apply]
  calc
    f x = f (x.1 • ((1,0) : domain p H) + ∑ k : H, point p k (x.2 k)) := congrArg f h.symm
    _ = _ := by
      rw [map_add, map_zsmul, map_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k _ =>
        padic_eval p (f.comp (point p k)) (x.2 k))

omit [Group H] in
/-- All additive maps into a finite elementary abelian group form a finite type. -/
theorem finite_hom (H W : Type) [Finite H] [AddCommGroup W]
    [Module (ZMod p) W] [Finite W] : Finite (domain p H →+ W) := by
  let := Fintype.ofFinite H
  let coeff : (domain p H →+ W) → W × (H → W) :=
    fun f => (f (1,0), fun k => f (point p k 1))
  refine Finite.of_injective coeff ?_
  intro f g h
  apply AddMonoidHom.ext
  intro x
  rw [eval_formula p f x, eval_formula p g x]
  have h₁ : f (1,0) = g (1,0) := congrArg Prod.fst h
  have h₂ k : f (point p k 1) = g (point p k 1) := congrArg (fun z => z.2 k) h
  simp only [h₁, h₂]

variable {p} (ρ : Representation (ZMod p) H W)

/-- Evaluate on the integer generator and at the identity basis vector. -/
def evaluate (f : EH (action p H) ρ) : ρ.invariants × W :=
  (⟨f.val (1,0), fun h => by
    rw [← f.property h (1,0)]
    rfl⟩, f.val (point p (1:H) 1))

private theorem evaluate_injective [Fintype H] : Injective (evaluate ρ) := by
  intro f g h
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  have h₁ : f.val (1,0) = g.val (1,0) := congrArg (fun z => z.1.val) h
  have h₂ : f.val (point p (1:H) 1) = g.val (point p (1:H) 1) := congrArg Prod.snd h
  have hk k : f.val (point p k 1) = g.val (point p k 1) := by
    rw [← action_point p k, f.property, g.property, h₂]
  rw [eval_formula p f.val x, eval_formula p g.val x]
  simp only [h₁, hk]

private theorem evaluate_surjective [Fintype H] : Surjective (evaluate ρ) := by
  rintro ⟨a,b⟩
  let f : domain p H →+ W := AddMonoidHom.mk' (fun x =>
    x.1 • a.val + ∑ k : H, PadicInt.toZMod (x.2 k) • ρ k b) fun x y => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add,
        add_smul, Finset.sum_add_distrib, add_add_add_comm]
  have hf : f ∈ eqHomSubgroup (action p H) ρ := by
    intro h x
    change x.1 • a.val + (∑ k : H, PadicInt.toZMod (x.2 (h⁻¹*k)) • ρ k b) =
      ρ h (x.1 • a.val + ∑ k : H, PadicInt.toZMod (x.2 k) • ρ k b)
    rw [map_add, map_zsmul, a.property h, map_sum]
    congr 1
    symm
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun k => by
      simp [map_smul, map_mul])
  refine ⟨⟨f,hf⟩, Prod.ext (Subtype.ext ?_) ?_⟩
  · change f (1,0) = a.val
    simp [f]
  · change f (point p (1:H) 1) = b
    simp [f, point_apply, Pi.single_apply, apply_ite PadicInt.toZMod, ite_smul]

/-- Equivariant maps correspond to a fixed vector and an arbitrary vector. -/
def equiv [Finite H] : EH (action p H) ρ ≃ ρ.invariants × W := by
  let := Fintype.ofFinite H
  exact Equiv.ofBijective (evaluate ρ) ⟨evaluate_injective ρ, evaluate_surjective ρ⟩

/-- The regular lattice term in the local Euler characteristic. -/
theorem card_EH [Finite H] :
    Nat.card (EH (action p H) ρ) = Nat.card ρ.invariants * Nat.card W :=
  (Nat.card_congr (equiv ρ)).trans (Nat.card_prod _ _)

end ECPoints.Lattice.Regular
