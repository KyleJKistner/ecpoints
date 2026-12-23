import MRField.Release.QAProbeInflation
import MRField.Release.QACornerPrimitive

/-! Use the very same choice of scalar cochain as the arithmetic
corner. We transfer solvability along the fixed Arch.group equivalence
and identify the two closed inertia kernels before making any choice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace QAProbe
open MRField OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open MRChecks.Cochains MRChecks.Primitive Local NumberField
namespace Inflation
variable {K : IntermediateField ℚ ℂ} [NumberField K]

theorem kernel_eq (S : Set (FinPlace K)) : kernel S = ramKernel S := by
  apply le_antisymm
  · apply Subgroup.topologicalClosure_minimal _ _ (inferInstance : IsClosed (ramKernel S : Set (GK K)))
    apply Subgroup.normalClosure_le_normal
    rintro g ⟨q,ρ,out,hg⟩
    exact inertiaAt_le_ramKernel S out hg
  let _ : (kernel S).Normal := normal S
  apply ramKernel_le_normal S (isClosed_closure)
  intro v hv g hg
  exact member S ⟨v.resPrime,pointAt v,by rwa [finPlace_pointAt],hg⟩

variable {k : Type} [Field k] [NumberField k] {p : ℕ}
local notation "G₀" => GK (Arch.number k)
local notation "φ" => Arch.group k
variable (S : Set (FinPlace (Arch.number k)))

theorem descends_iff {M : Type} (f : G₀ → M) :
    Inflated S f ↔ QACorner.Descends S (fun g : SAV.GK k => f (φ g)) := by
  unfold Inflated Quotient
  rw [kernel_eq]
  constructor
  · rintro ⟨r,lr,h⟩
    exact ⟨r,lr,fun g => (h (φ g)).symm⟩
  rintro ⟨r,lr,h⟩
  refine ⟨r,lr,fun g => ?_⟩
  obtain ⟨g,rfl⟩ := (Arch.group k).surjective g
  exact (h g).symm

variable [act : DistribMulAction (GK (Arch.number k)) (ZMod p)]

abbrev transportAction (k : Type) [Field k] [NumberField k] (p : ℕ)
    [DistribMulAction (GK (Arch.number k)) (ZMod p)] :
    DistribMulAction (SAV.GK k) (ZMod p) :=
  DistribMulAction.compHom (ZMod p) (Arch.group k).toMonoidHom

local instance : DistribMulAction (SAV.GK k) (ZMod p) := transportAction k p
variable (w : GK (Arch.number k) → GK (Arch.number k) → ZMod p)

theorem solves_iff (f : G₀ → ZMod p) :
    Solves (Inflated S) w f ↔
      Solves (QACorner.Descends S) (fun g h : SAV.GK k => w (φ g) (φ h)) (fun g => f (φ g)) := by
  rw [Solves,Solves,descends_iff]
  apply and_congr_right
  intro _
  constructor
  · intro e g h
    rw [← e,d1,d1,map_mul]
    rfl
  intro e g h
  obtain ⟨g,rfl⟩ := (Arch.group k).surjective g
  obtain ⟨h,rfl⟩ := (Arch.group k).surjective h
  rw [← e,d1,d1,map_mul]
  rfl

def chosen : G₀ → ZMod p :=
  fun g => QACorner.canonical S (fun x y : SAV.GK k => w (φ x) (φ y)) ((Arch.group k).symm g)

theorem chosen_apply (g : SAV.GK k) :
    chosen S w (φ g) = QACorner.canonical S (fun x y : SAV.GK k => w (φ x) (φ y)) g := by
  rw [chosen,MulEquiv.symm_apply_apply]

theorem chosen_solves (ok : ∃ f, Solves (Inflated S) w f) :
    Solves (Inflated S) w (chosen S w) := by
  rw [solves_iff]
  simp only [chosen_apply]
  apply solves
  obtain ⟨f,e⟩ := ok
  exact ⟨_,(solves_iff S w f).mp e⟩

end Inflation
end QAProbe
#print axioms QAProbe.Inflation.kernel_eq
#print axioms QAProbe.Inflation.descends_iff
#print axioms QAProbe.Inflation.solves_iff
#print axioms QAProbe.Inflation.chosen_apply
#print axioms QAProbe.Inflation.chosen_solves
