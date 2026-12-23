import MRField.Release.ScoutFixedCharacters

/-!
# Finiteness of the uniform error space

A finite test list over one splitting field and representatives of
the finite quotient detect the whole crossed homomorphism. Neither
the moving primes nor the local conditions enter this argument.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh Arith.Idele
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Procyclic.Defect
open Selmer Selmer.Primitive Selmer.Bar Filter Topology Function Module
open Multiplicative NumberField
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {S U : Set (FinPlace K)} {s : Set Nat.Primes}
local notation "k" => ZMod p
local notation "π" => QuotientGroup.mk' (ramKernel U)
local notation "V" => Detection.support K s

variable (fix : ∀ g, tateLine K p g = 1)
variable {B : IntermediateField ℚ ℂ} [NumberField B] (h : B ≤ K)
    {H : Type} [AddCommGroup H] [Module (ZMod p) H]
    (a : GK B →* H ≃ₗ[ZMod p] H)
    (tr : ∀ u : GK K, a (inclusion_GK h u) = 1)
    {E : Set (FinPlace B)}

local notation "lift₀" => inclusion_GK h
local notation "D" => Dual k H
local notation "id₀" => MonoidHom.id (GK B)

variable {Γ : Type} [Group Γ] [Finite Γ] (q : GK B →* Γ)
    (normal : q.ker = GKrel B K) (onto : Surjective q)

include fix tr normal onto in
theorem global_tests (he : E.Finite) :
    ∃ T : Finset (GK B), ∀ x ∈ fixedSpace a E, (∀ t ∈ T, x t = 0) → x = 0 := by
  obtain ⟨U,hu⟩ := subgroup_tests fix h a tr he
  obtain ⟨r,hr⟩ := onto.hasRightInverse
  let _ := Fintype.ofFinite Γ
  refine ⟨U.image (inclusion_GK h) ∪ Finset.univ.image r,fun x hx zero => ?_⟩
  have rest := hu x hx (fun u hmem => zero _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ hmem)))
  funext g
  let u : GK K := ⟨_,part_mem q normal r hr g⟩
  have h₀ : x (g * (r (q g))⁻¹) = 0 := rest u
  have h₁ : x (r (q g)) = 0 := zero _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hx' : primal a id₀ x := hx.1
  have e := hx'.2 (g * (r (q g))⁻¹) (r (q g))
  rw [inv_mul_cancel_right,h₀,h₁,map_zero,add_zero] at e
  exact e

theorem fixed_finite [FiniteDimensional k H] (lc : IsLocallyConstant a) (he : E.Finite) :
    FiniteDimensional k (fixedSpace a E) := by
  let R := a.ker ⊓ (tateLine B p).ker
  have ot : IsLocallyConstant (tateLine B p) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr (lc_tateLine B p)
  have o : IsOpen (R : Set (GK B)) := (lc.isOpen_fiber 1).inter (ot.isOpen_fiber 1)
  obtain ⟨K,hK,h,e⟩ := exists_GKrel_eq R o
  have : (GKrel B K).Normal := e.symm ▸ (inferInstance : R.Normal)
  let _ := incAlg h
  have acts (u : GK K) : inclusion_GK h u ∈ R :=
    e ▸ (show inclusion_GK h u ∈ GKrel B K from u.property)
  have fixed (u : GK K) : tateLine K p u = 1 := (acts u).2
  obtain ⟨T,test⟩ := global_tests fixed h a (fun u => (acts u).1)
    (restrictRel h) (ker_restrictRel h) (restrictRel_surjective h) he
  let i := inspect (fixedSpace a E).subtype T
  apply FiniteDimensional.of_injective i
  apply (injective_iff_map_eq_zero i).mpr
  intro x hx
  exact Subtype.ext (test x.val x.property (fun t ht => congrFun hx ⟨t,ht⟩))

end MRScout.Residual
#print axioms MRScout.Residual.global_tests
#print axioms MRScout.Residual.fixed_finite
