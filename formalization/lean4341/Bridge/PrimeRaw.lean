import Bridge.PrimeReciprocity
import Bridge.PrimeDetection
import Bridge.GKSRaw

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

namespace ECPoints.Global.Prime
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP (Orbit)
open Function Module Procyclic SylowPower
open Selmer Primitive Boundary ResidualRows ContinuousFibre ContinuousTail ArithDual
open ScalarRealization
open Detection (pi fieldEquiv)
open scoped Topology
attribute [local instance] factInterp
open Arithmetic (Bottom supQ includePlaces)

variable (e : Embeddings) {p : Nat.Primes}
  {s t : Set Nat.Primes}
local notation "k" => ZMod p
local notation "T" => supQ t
local notation "S" => supQ s
local notation "R" => GKS T
variable {Q : Type} [Group Q] [Finite Q] (φ : GKS (supQ s) →* Q) (P : Sylow p Q)
  (lc : IsLocallyConstant φ) (sur : Surjective φ)
  (hp : p ∈ s)
  (hχ : φ.ker ≤ (character hp).ker)
  (M : Marks s)
local notation "X" => Q ⧸ (P : Subgroup Q)
local notation "χ" => character hp

include hχ in
theorem witness (odd : 2 < p.val) (fin : s.Finite) :
    ∃ (t : Set Nat.Primes) (i : s ⊆ t) (_ : Fintype t),
      Nonempty (Support.Witness (support e i M) φ P lc sur χ) := by
  obtain ⟨t,ft,i,tests⟩ := exists_tests e φ P lc sur hp hχ odd fin
  let := ft.fintype
  let j := includePlaces i
  let N := M.extend i
  obtain ⟨L,I,hi,recip⟩ := scalar_data e (i hp) odd N ((χ).comp (project i))
    (project_char i hp) (Arithmetic.enlargedConditions j (Detection.away hp))
  refine ⟨t,i,inferInstance,⟨?_⟩⟩
  exact {
    cont := fun v => continuous_loc e t v.val
    ℓ := fun v => v.val
    b := fun v => Curve.atPrime p v.val
    agree := fun v => agree e hp v.val
    deg := fun v _ => Curve.northDegree v.val
    away := away i hp
    total := degree_sum (i hp)
    H := Arithmetic.enlargedConditions j (Detection.away hp)
    K := L
    I := I
    hi := hi
    recip := recip
    tests := tests N }

variable {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
  {μ : Representation (ZMod p) (GKS (supQ s)) V}
  (G : Diagram (sites e M) μ (𝓝) (fun _ => 𝓝))
  [StarRing (ZMod p)] [TrivialStar (ZMod p)] {f : Translation.Form (ZMod p) V}
  (sim : ∀ g x y, f.pair (μ g x) (μ g y) = character hp g * f.pair x y)
  (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V) (pair : ∀ x y, B x y = f.pair x y)

include sur hχ pair in
theorem raw [Fintype X] (odd : 2 < p.val) (fin : s.Finite)
    (hm : φ.ker ≤ μ.ker) (dim : finrank k V = 2) :
    InjectivePower φ P G lc sim := by
  obtain ⟨t,i,_,⟨D⟩⟩ := witness e φ P lc sur hp hχ M odd fin
  exact D.raw_eq hχ sim B pair (retained e i M) G hm dim (Arithmetic.two_ne_zero odd)

end ECPoints.Global.Prime

#print axioms ECPoints.Global.Prime.witness
#print axioms ECPoints.Global.Prime.raw
