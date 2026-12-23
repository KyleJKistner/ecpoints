import MRField.Release.ScoutResidualFixed

/-!
# Testing fixed-support cocycles

Detect a scalar character by finitely many elements over the splitting
field. This works even at places over the residue characteristic. We
only need vanishing on inertia after passing to the splitting field.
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

include fix in
theorem character_tests (hu : U.Finite) :
    ∃ T : Finset (GK K), ∀ b : Kˣ,
      (∀ w ∉ U, ∀ u ∈ inertiaGroup w, Kummer.cocycle p b u = 0) →
      (∀ u ∈ T, Kummer.cocycle p b u = 0) → ∀ u, Kummer.cocycle p b u = 0 := by
  have := Inertia.finite_chars fix hu
  let A := {z : Characters p U // ∃ u : GK K, z.val (π u) ≠ 0}
  let _ := Fintype.ofFinite A
  choose g hg using fun z : A => z.property
  refine ⟨Finset.univ.image g,fun x off seen u => ?_⟩
  have no : ramKernel U ≤ (Kummer.character fix x).ker := by
    have closed := ((IsLocallyConstant.iff_eventually_eq _).mpr (Kummer.lc p x)).isClosed_fiber 0
    exact ramKernel_le_normal U closed off
  let b := QuotientGroup.lift (ramKernel U) (Kummer.character fix x) no
  have lc : IsLocallyConstant b := by
    intro W
    rw [← (QuotientGroup.isQuotientMap_mk (ramKernel U)).isOpen_preimage]
    exact (((IsLocallyConstant.iff_eventually_eq _).mpr (Kummer.lc p x)).comp ofAdd) W
  let z : Characters p U := ⟨fun s => (b s).toAdd,lc.comp toAdd,fun s t => by
    change (b (s*t)).toAdd = (b t).toAdd + (b s).toAdd
    rw [map_mul,add_comm]
    rfl⟩
  by_contra hn
  let w : A := ⟨z,u,hn⟩
  exact hg w (seen (g w) (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

include fix tr in
theorem subgroup_tests (he : E.Finite) :
    ∃ T : Finset (GK K), ∀ x ∈ fixedSpace a E,
      (∀ u ∈ T, x (lift₀ u) = 0) → ∀ u, x (lift₀ u) = 0 := by
  have hu : ((FinPlace.comap (inc h)) ⁻¹' E).Finite :=
    Set.Finite.preimage' he (fun _ _ => FinPlace.finite_comap ..)
  obtain ⟨T,test⟩ := character_tests fix hu
  refine ⟨T,fun x hx zero u => ?_⟩
  have hx' : primal a id₀ x := hx.1
  have left : on_left h x := by
    intro g t
    rw [hx'.2,MonoidHom.id_apply,tr]
    rfl
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro f
  obtain ⟨b,hb⟩ := scalar h fix x hx'.1 left f
  rw [hb]
  apply test b _ _ u
  · intro w hw t ht
    rw [← hb]
    suffices x (lift₀ t) = 0 by rw [this,map_zero]
    let v : Point := ⟨w.resPrime,pointAt w⟩
    have hv : site B v ∉ E := by
      have eq : w.comap (inc h) = site B v := by
        rw [← finPlace_pointAt w,comap_finPlace _ h]
      exact fun hv => hw (show w.comap (inc h) ∈ E from eq.symm ▸ hv)
    refine hx.2 v hv _ ?_ (tr t)
    obtain ⟨i,hi,rfl⟩ := ht
    exact ⟨⟨i.val,localGal_antitone _ h i.property⟩,hi,rfl⟩
  · intro t ht
    rw [← hb,zero _ ht,map_zero]

end MRScout.Residual
#print axioms MRScout.Residual.character_tests
#print axioms MRScout.Residual.subgroup_tests
