import MRField.Release.ScoutLocalTests
import OAI.NumberTheory.Transcendence.Arith.Artin.GaloisAPI

/-!
# Finite tests on the base field

A crossed homomorphism is additive on the left along the splitting
subgroup. Kummer tests detect its restriction there. Representatives
of the finite quotient then detect the remaining local values.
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

variable {B : IntermediateField ℚ ℂ} [NumberField B] (h : B ≤ K)
  {M : Type} [AddCommGroup M] [Module (ZMod p) M]
  {Γ : Type} [Group Γ] (q : GK B →* Γ) (normal : q.ker = GKrel B K)
local notation "lift₀" => inclusion_GK h

variable (fix : ∀ g, tateLine K p g = 1)

def on_left (z : GK B → M) : Prop :=
  ∀ g : GK K, ∀ t, z (lift₀ g * t) = z (lift₀ g) + z t

omit [NumberField B] in
include fix in
theorem scalar (z : GK B → M) (lc : IsLocallyConstant z)
    (add : on_left h z) (f : Dual k M) :
    ∃ a : Kˣ, ∀ g : GK K, f (z (lift₀ g)) = Kummer.cocycle p a g := by
  apply kummer_all fix ((IsLocallyConstant.iff_eventually_eq _).mp
    ((lc.comp_continuous (continuous_inclusion_GK h)).comp f))
  funext g t
  simp only [s1,Function.comp_apply,Pi.zero_apply,map_mul,add g _,map_add,fix,one_mul]
  abel

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)

omit [NumberField B] in
include fix in
theorem over_tests :
    ∃ T : Finset (GK B), ∀ z : GK B → M, IsLocallyConstant z → on_left h z →
      (∀ t ∈ T, z t = 0) → ∀ g : localGal K ι, z (lift₀ (resK K ι g)) = 0 := by
  obtain ⟨T,ht⟩ := tests ι fix
  refine ⟨T.image (fun g => lift₀ (resK K ι g)),fun z lc add hh g => ?_⟩
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro f
  obtain ⟨a,ha⟩ := scalar h fix z lc add f
  rw [ha]
  apply ht a _ g
  intro u hu
  rw [← ha,hh _ (Finset.mem_image_of_mem _ hu),map_zero]

omit [NumberField K] [NumberField B] in
include normal in
theorem to_top (u : localGal B ι) (hu : q (resK B ι u) = 1) :
    ∃ v : localGal K ι, lift₀ (resK K ι v) = resK B ι u := by
  have hm : resK B ι u ∈ GKrel B K := by
    rw [← normal,MonoidHom.mem_ker]
    exact hu
  exact ⟨⟨u.val,hm⟩,rfl⟩

variable [Finite Γ]

omit [NumberField B] in
include fix normal in
theorem place_tests :
    ∃ T : Finset (GK B), ∀ z : GK B → M, IsLocallyConstant z → on_left h z →
      (∀ t ∈ T, z t = 0) → ∀ g ∈ decompAt B ι, z g = 0 := by
  let j := q.comp (resK B ι)
  let _ := Fintype.ofFinite j.range
  obtain ⟨a,ha⟩ := Surjective.hasRightInverse (MonoidHom.rangeRestrict_surjective j)
  obtain ⟨T,hT⟩ := over_tests (M := M) h fix ι
  refine ⟨T ∪ Finset.univ.image (fun i => resK B ι (a i)),fun z lc add zero => ?_⟩
  rintro _ ⟨u,rfl⟩
  let y := a (j.rangeRestrict u)
  have eq : j y = j u := congrArg Subtype.val (ha _)
  have nul : q (resK B ι (u / y)) = 1 := by
    change j (u/y) = 1
    rw [map_div,eq,div_self']
  obtain ⟨v,hv⟩ := to_top h q normal ι _ nul
  have hx : lift₀ (resK K ι v) * resK B ι y = resK B ι u := by
    rw [hv,← map_mul,div_mul_cancel]
  rw [← hx,add,hT z lc add (fun t ht => zero t (Finset.mem_union_left _ ht)),zero_add]
  exact zero _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
    (Finset.mem_univ (j.rangeRestrict u))))

end MRScout.Residual
#print axioms MRScout.Residual.on_left
#print axioms MRScout.Residual.scalar
#print axioms MRScout.Residual.over_tests
#print axioms MRScout.Residual.to_top
#print axioms MRScout.Residual.place_tests
