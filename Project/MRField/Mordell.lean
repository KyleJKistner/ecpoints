import MRField.Layer
import MRField.Twist

/-!
# Mordell-Weil finiteness for the trace-zero twist
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

namespace Orbit
variable {G M C : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
  [CommGroup C] [Fintype C] (H : Subgroup C) (ρ : DiscreteAction G M)
  (φ : G →* C) (hc : IsLocallyConstant φ)

def evaluate (hc : IsLocallyConstant φ) : (twist H ρ φ hc).fixed →+ M where
  toFun F := F.val.val 1
  map_zero' := rfl
  map_add' _ _ := rfl

theorem evaluate_law (hc : IsLocallyConstant φ) (F : (twist H ρ φ hc).fixed) (g : G) :
    ρ.act g (evaluate H ρ φ hc F) = F.val.val (φ g) := by
  change ρ.act g (F.val.val 1) = _
  simpa only [mul_one] using (twist_fixed H ρ φ hc _).mp F.property g 1

theorem evaluate_inj (hc : IsLocallyConstant φ) (ho : Function.Surjective φ) :
    Function.Injective (evaluate H ρ φ hc) := by
  intro F J he
  apply Subtype.ext
  apply Subtype.ext
  funext i
  obtain ⟨g,rfl⟩ := ho i
  rw [← evaluate_law,← evaluate_law,he]

variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
  {χ : Character k} (ψ : GK k →* C)

theorem mw (hc : IsLocallyConstant ψ) (ho : Function.Surjective ψ) (hk : χ.ker ≤ ψ.ker) :
    Module.Finite ℤ (twist H (pointAction A k) ψ hc).fixed := by
  have := χ.galois.1
  let _ := NumberField.of_module_finite k χ.cut
  have := Models.finite_generation A χ.cut
  have : Module.Finite ℤ (ptsAt A χ.cut) := Module.Finite.of_surjective
    (A.map χ.cut.val).rangeRestrict.toIntLinearMap (A.map χ.cut.val).rangeRestrict_surjective
  let f := evaluate H (pointAction A k) ψ hc
  have hm (F) : f F ∈ ptsAt A χ.cut := by
    apply (overField A _ _).mpr
    intro g hg
    have he := evaluate_law H (pointAction A k) ψ hc F g
    rw [MonoidHom.mem_ker.mp (hk hg)] at he
    exact he
  exact Module.Finite.of_injective (f.codRestrict _ hm).toIntLinearMap
    (fun _ _ he => evaluate_inj H _ ψ hc ho (congrArg Subtype.val he))

omit [NumberField k] in
theorem rising_iff (hc : IsLocallyConstant ψ) (ho : Function.Surjective ψ) :
    Rising A ψ H ↔ ∃ x : (twist H (pointAction A k) ψ hc).fixed, InfiniteOrder x := by
  let f := evaluate H (pointAction A k) ψ hc
  constructor
  · rintro ⟨F,he,hz,hi⟩
    let x : (twist H (pointAction A k) ψ hc).fixed :=
      ⟨⟨F,hz⟩,(twist_fixed H _ ψ hc _).mpr he⟩
    refine ⟨x,fun n hn ht => hi n hn ?_⟩
    change n • f x = 0
    rw [← map_nsmul,ht,map_zero]
  rintro ⟨x,hx⟩
  refine ⟨x.val.val,(twist_fixed H _ ψ hc _).mp x.property,x.val.property,fun n hn ht => ?_⟩
  apply hx n hn
  apply evaluate_inj H _ ψ hc ho
  rw [map_nsmul,map_zero]
  exact ht

end Orbit
end MRField
#print axioms MRField.Orbit.mw
#print axioms MRField.Orbit.rising_iff
