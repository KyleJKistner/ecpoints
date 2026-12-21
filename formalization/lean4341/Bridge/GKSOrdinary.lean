import Bridge.GKSDetection

/-!
# Existence of a single enlarged support for the scalar tests

The auxiliary field is fixed before enlarging. The subgroup of the
larger Galois group is its full preimage, so no second enlargement
or additional class-group hypothesis is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8500

namespace ECPoints.Global.Arithmetic
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP (Orbit)
open Function Module Procyclic
open Detection (pi fieldEquiv)
open scoped Topology
attribute [local instance] factInterp

variable {p : Nat.Primes} {K : IntermediateField ℚ ℂ} [NumberField K]
  {s t : Set Nat.Primes}
local notation "k" => ZMod p
local notation "T" => supQ t
local notation "S" => supQ s
local notation "R" => GKS T
local notation "J" => Detection.support K t

theorem includePlaces (h : s ⊆ t) : supQ s ⊆ supQ t := fun _ hv => h hv

theorem projection_pi (h : s ⊆ t) : (projection (includePlaces h)).comp (pi t) = pi s :=
  rfl

variable {Q : Type} [Group Q] [Finite Q] (φ : GKS (supQ s) →* Q) (P : Sylow p Q)
  (lc : IsLocallyConstant φ) (sur : Surjective φ)
  (hs : ∀ v ∉ supQ s, ¬v.resPrime.val ∣ p.val)
  (hχ : φ.ker ≤ (quotientTate (supQ s) p hs).ker)

local notation "X" => Q ⧸ (P : Subgroup Q)
local notation "U" => Subgroup.comap φ (P : Subgroup Q)

omit [Finite Q] [NumberField K] in
include hχ in
theorem fixed (e : GK K = (U).comap (pi s)) (g : GK K) : tateLine K p g = 1 := by
  have hg : pi s g.val ∈ U := by
    change g.val ∈ (U).comap (pi s)
    rw [← e]
    exact g.property
  exact SylowPower.scalar_fixed φ P hχ ⟨_,hg⟩

omit [Finite Q] [NumberField K] in
theorem fixed_extended (e : GK K = (U).comap (pi s)) (h : s ⊆ t) :
    GK K = (Subgroup.comap (φ.comp (projection (includePlaces h))) (P : Subgroup Q)).comap
      (pi t) := by
  rw [Subgroup.comap_comap,MonoidHom.comp_assoc,projection_pi h,← Subgroup.comap_comap]
  exact e

include lc sur hχ in
theorem exists_tests (odd : 2 < p.val) (fin : s.Finite) :
    ∃ t : Set Nat.Primes, t.Finite ∧ ∃ i : s ⊆ t, ∀ [Fintype (supQ t)] (M : Marks (supQ t)),
      let π := projection (includePlaces i)
      let := MulAction.compHom X (φ.comp π)
      PermutationTest.Tests (sites M) (SylowPower.orbit (φ.comp π) P
        (lc.comp_continuous (projection_quotient _).continuous)
        (sur.comp (projection_quotient _).surjective)) p := by
  obtain ⟨K,hK,e⟩ := Detection.exists_field (t := s) (U) (lc (P : Subgroup Q))
  have fix := fixed φ P hs hχ e
  obtain ⟨t,ht,i,hp,clears,W,_,dim,detect⟩ := Detection.detected fix odd fin
  refine ⟨t,ht,i,?_⟩
  intro _ M
  let π := projection (includePlaces i)
  let := MulAction.compHom X (φ.comp π)
  exact stabilizer_tests (fixed_extended φ P e i)
    (SylowPower.orbit (φ.comp π) P
      (lc.comp_continuous (projection_quotient _).continuous)
      (sur.comp (projection_quotient _).surjective)) M fix odd hp clears W dim detect

end ECPoints.Global.Arithmetic

#print axioms ECPoints.Global.Arithmetic.exists_tests
