import MRField.Coordinates
import MRField.SplitLift

/-!
# Finiteness at every parameter level
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

namespace Change
open Orbit
variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
    {p a : ℕ} [hp : Fact p.Prime] (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ)

/-- Record values on the kernel and on a section of the character.
For the kernel use genuine Selmer conditions on the splitting field. -/
theorem finite_at (hc : IsLocallyConstant φ)
    (hSha : ∀ (J : Type) [Field J] [NumberField J] [Algebra k J], Finite (A.Sha J))
    (n : ℕ) : Finite (selmer A φ hc n) := by
  obtain ⟨J,hJ,f,he⟩ := split_ker φ hc
  haveI := NumberField.of_module_finite k J
  have hf : ∀ g, φ (f.res g) = 1 := fun g =>
    show f.res g ∈ φ.ker from (SetLike.ext_iff.mp he _).mp ⟨g,rfl⟩
  have hrep : ∀ j : φ.range, ∃ x, φ x = j.val := fun j => j.prop
  choose r hr using hrep
  let val : selmer A φ hc n → φ.range → level (D A p a k) n :=
    fun z j => ⟨z.val.val (r j),(level.mem _ _).mpr ((selmer_iff A φ hc _ _).mp z.prop _)⟩
  have := finite_level p a A n
  have := Ordinary.finite_cocycles A J (hSha J) (pow_pos hp.out.pos n)
  apply Finite.of_injective (fun z : selmer A φ hc n => (coords A φ f hc hf z,val z))
  intro z w h
  have h1 : coords A φ f hc hf z = coords A φ f hc hf w := congrArg Prod.fst h
  have h2 : val z = val w := congrArg Prod.snd h
  have hres (g : GK J) : z.val.val (f.res g) = w.val.val (f.res g) := by
    apply Subtype.ext
    funext i
    apply A.map_injective f.top
    exact congrArg (fun c : Ordinary.selZ A J (p^n) => c.val.val.val g) (congrFun h1 i)
  apply Subtype.ext
  apply Subtype.ext
  funext x
  let j : φ.range := ⟨φ x,x,rfl⟩
  have hx : (r j)⁻¹ * x ∈ f.res.range := by
    rw [he,MonoidHom.mem_ker,map_mul,map_inv,hr]
    exact inv_mul_cancel _
  obtain ⟨g,hg⟩ := hx
  have eq : x = r j * f.res g := by rw [hg,mul_inv_cancel_left]
  have hv : z.val.val (r j) = w.val.val (r j) := congrArg Subtype.val (congrFun h2 j)
  rw [eq,z.val.prop.1.2,w.val.prop.1.2,hv,hres]

theorem finite_parameter (hc : IsLocallyConstant φ)
    (hSha : ∀ (J : Type) [Field J] [NumberField J] [Algebra k J], Finite (A.Sha J)) :
    Finite (parameter A φ hc).ker := by
  have h := finite_at A φ hc hSha 1
  rw [selmer,level.one] at h
  exact h

end Change
end MRField
#print axioms MRField.Change.finite_parameter
