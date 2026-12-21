import Bridge.GKSFields
import Bridge.GKSOrdinary
import Bridge.SupportEq

/-!
# Compact injection over the rational restricted Galois group

The sole enlargement is selected by the auxiliary field of the given
coset action. The compact adjoint on the original support uses the
actual arithmetic sites and no Euler or trace exactness hypothesis.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 8500

namespace ECPoints.Global.Arithmetic
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP (Orbit)
open Function Module Procyclic SylowPower
open Selmer Primitive Boundary ResidualRows ContinuousFibre ContinuousTail ArithDual
open ScalarRealization
open Detection (pi fieldEquiv)
open scoped Topology
attribute [local instance] factInterp

variable {p : Nat.Primes}
  {s t : Set Nat.Primes}
local notation "k" => ZMod p
local notation "T" => supQ t
local notation "S" => supQ s
local notation "R" => GKS T
variable {Q : Type} [Group Q] [Finite Q] (φ : GKS (supQ s) →* Q) (P : Sylow p Q)
  (lc : IsLocallyConstant φ) (sur : Surjective φ)
  (hs : ∀ v ∉ supQ s, ¬v.resPrime.val ∣ p.val)
  (hχ : φ.ker ≤ (quotientTate (supQ s) p hs).ker)
  (M : Marks (supQ s))
local notation "X" => Q ⧸ (P : Subgroup Q)
local notation "χ" => quotientTate S p hs

include hχ in
theorem witness (odd : 2 < p.val) (fin : s.Finite) :
    ∃ (t : Set Nat.Primes) (i : s ⊆ t) (_ : Fintype (supQ t)),
      Nonempty (Support.Witness (support (includePlaces i) M) φ P lc sur χ) := by
  obtain ⟨t,ft,i,tests⟩ := exists_tests φ P lc sur hs hχ odd fin
  let := (Detection.support_finite Bottom ft).fintype
  let j := includePlaces i
  let N := M.extend j
  have ht : ∀ v ∉ supQ t, ¬v.resPrime.val ∣ p.val :=
    fun v h => hs v (fun a => h (j a))
  obtain ⟨L,I,hi,recip⟩ := scalar_data ht odd N ((χ).comp (projection j))
    (projection_tate j hs ht) (enlargedConditions j hs)
  refine ⟨t,i,inferInstance,⟨?_⟩⟩
  exact {
    cont := fun _ => continuous_quotientLoc _ _
    ℓ := fun v => v.val.resPrime
    b := fun v => base p v.val
    agree := fun v => agree hs v.val
    deg := fun v _ => degree N v
    away := away j hs M
    total := degree_sum ht
    H := enlargedConditions j hs
    K := L
    I := I
    hi := hi
    recip := recip
    tests := tests N }

theorem two_ne_zero (odd : 2 < p.val) : (2 : k) ≠ 0 := by
  rw [← Nat.cast_ofNat,Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) odd

variable {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
  {μ : Representation (ZMod p) (GKS (supQ s)) V}
  (G : Diagram (sites M) μ (𝓝) (fun _ => 𝓝))
  [StarRing (ZMod p)] [TrivialStar (ZMod p)] {f : Translation.Form (ZMod p) V}
  (sim : ∀ g x y, f.pair (μ g x) (μ g y) = quotientTate (supQ s) p hs g * f.pair x y)
  (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V) (pair : ∀ x y, B x y = f.pair x y)

theorem retained (h : s ⊆ t) : Support.topSites (support (includePlaces h) M) =
    ⟨sites M,fun _ => inferInstance⟩ := rfl

include sur hχ pair in
theorem raw [Fintype X] (odd : 2 < p.val) (fin : s.Finite)
    (hm : φ.ker ≤ μ.ker) (dim : finrank k V = 2) :
    InjectivePower φ P G lc sim := by
  obtain ⟨t,i,_,⟨D⟩⟩ := witness φ P lc sur hs hχ M odd fin
  exact D.raw_eq hχ sim B pair (retained M i) G hm dim (two_ne_zero odd)

end ECPoints.Global.Arithmetic

#print axioms ECPoints.Global.Arithmetic.witness
#print axioms ECPoints.Global.Arithmetic.raw
