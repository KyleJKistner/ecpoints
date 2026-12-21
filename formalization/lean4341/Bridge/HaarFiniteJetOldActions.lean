import Bridge.HaarFiniteJetPriorArray
import Bridge.HaarFiniteJetInertia

/-!
# Old inertia on the earlier successful positions

The old action hypotheses for the curve image are consequences of
isolated residue values on the earlier positions and the base change
identity from the comparison chart.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open Selmer Selmer.SwitchRing ReadRing DualNumber TrivSqZeroExt ResidualRows Matrix
open scoped Classical Fin.CommRing

variable {p : Nat.Primes} {k j l d : ℕ} {Γ I : Type} [Group Γ]
  (place : Fin j × Fin l ↪ I) (q : Fin j × Fin l) (V : ResidualMatrix p d)
  (ψ : I → Additive Γ →+ Fin (p.val ^ (k + 1))) (r : Fin j × Fin l → ℕ)

def previousPositions : ↥(earlier r q) ↪ I :=
  (Function.Embedding.subtype (· ∈ earlier r q)).trans place

theorem oldArrayTest_absent (i : I) (hn : i ∉ Set.range (previousPositions place q r)) :
    ((oldArrayTest place q V ψ r).t i).fst = 0 := by
  change priorProjection (ZMod p.val) (j - 1) (earlier r q)
    (jetSlot p place (earlier r q) q i).fst = 0
  by_cases hi : i ∈ Set.range place
  · obtain ⟨y, rfl⟩ := hi
    have hy : y ∉ earlier r q := fun h => hn ⟨⟨y, h⟩, rfl⟩
    rw [jetSlot_apply, jetVariable]
    split
    · exact map_zero _
    · rw [algebraMap_eq_inl, fst_inl, oldVariable, ite_eq_right hy, map_zero]
  · rw [jetSlot_unused place (earlier r q) q i hi]
    exact map_zero _

theorem scaled_generate (p : Nat.Primes) (e : ℕ) {T : Type}
    (b : T → ZMod p.val) (hn : ∀ i, b i ≠ 0) :
    Subring.closure (Set.range fun i =>
      1 + algebraMap (ZMod p.val) (Poly (ZMod p.val) T e) (b i) *
        variableAt (ZMod p.val) T e i) = ⊤ := by
  let h := algebraMap (ZMod p.val) (Poly (ZMod p.val) T e)
  let S := Subring.closure (Set.range fun i =>
    1 + h (b i) * variableAt (ZMod p.val) T e i)
  have scalars (a : ZMod p.val) : h a ∈ S := by
    rw [← ZMod.natCast_zmod_val a, map_natCast]
    induction a.val with
    | zero => rw [Nat.cast_zero]; exact S.zero_mem
    | succ n ih => rw [Nat.cast_succ]; exact S.add_mem ih S.one_mem
  have vars (i : T) : variableAt (ZMod p.val) T e i ∈ S := by
    have hm : 1 + h (b i) * variableAt (ZMod p.val) T e i ∈ S :=
      Subring.subset_closure (Set.mem_range_self i)
    have hd := S.sub_mem hm S.one_mem
    rw [add_sub_cancel_left] at hd
    have hx := S.mul_mem (scalars (b i)⁻¹) hd
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hn i), map_one, one_mul] at hx
    exact hx
  apply top_unique
  intro y hy
  clear hy
  change y ∈ S
  induction y using ReadRing.induction_on (ZMod p.val) T e with
  | constant a => exact scalars a
  | add _ _ ha hb => exact S.add_mem ha hb
  | mul _ i ha => exact S.mul_mem ha (vars i)

variable {B Λ F U E : Type*} [Group Λ] [Group F]
  [AddCommGroup U] [Module (ZMod p.val) U]
  [Fintype I] [CommRing B] [Fintype E] [DecidableEq E]
  [StarRing (ZMod p.val)] [StarRing (OldRing p r q)]
  {L : Λ →* Module.End (ZMod p.val) U}
  (e : U ≃ₗ[ZMod p.val] ZMod p.val × ZMod p.val)
  (obs : Λ →* Multiplicative (↥(earlier r q) → ZMod p.val))
  {f : Translation.Form (OldRing p r q) (E → OldRing p r q)}
  {c : Frobenius.Cochain f F (Fin d)} {f₀ : Translation.Form (ZMod p.val) U}
  {π : Λ →* F} (red : JetReduction c π f₀ L) (s : Γ →* Λ) (onto : Function.Surjective s)
  (read : ∀ g i, (obs (s g)).toAdd i =
    ((SwitchRing.Frame.Arithmetic.ν ψ g).toAdd (place i.val)).val)
  (a : Γ →* Matrix E E B) (ρ : B →+* ZMod p.val)
  (base : ∀ g x, c.L (π (s g)) x = (oldArrayTest place q V ψ r).oldScalar g •
    ((a g).map ((algebraMap (ZMod p.val) (OldRing p r q)).comp ρ) *ᵥ x))

def previousActions (isolated : IsolatedValues L obs) :
    InertiaActions (planeAction e L) obs π c :=
  inertia_of_positions e obs (oldArrayTest place q V ψ r) (previousPositions place q r)
    (variableAt (ZMod p.val) (↥(earlier r q)) (j - 1))
    (oldArrayTest_variable place q V ψ r) (oldArrayTest_absent place q V ψ r)
    (scaled_generate p (j - 1)) red s onto read a ρ base isolated

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.oldArrayTest_absent
#print axioms ECPoints.Conductor.HaarFinite.scaled_generate
#print axioms ECPoints.Conductor.HaarFinite.previousActions
