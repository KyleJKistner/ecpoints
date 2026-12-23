import MRField.Release.Selmer.FibreMorphism
import MRField.Release.Selmer.MixedComparison
import MRField.Release.Selmer.ExcisionMapsProduct
import MRField.Release.Selmer.MixedModelData

/-!
# The two traces need only agree on local classes

Compare the integral contraction to an independently normalized model
after a change of coefficients. First reduce the cup to a common field
and a closed compact cochain. Scalar vanishing in degree three reduces
the trace comparison to the normalization on local two-cocycles.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.MixedModel.Data
open ContinuousFibre Primitive ResidualRows Boundary Bar Subcomplex
  ResidualSplitting Reduction ScalarRealization ScalarRealization.Compact
variable {E k : Type*} [CommRing E] [Field k]
variable {V W Γ S ι : Type*} [StarRing E] [StarRing k]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module k W] [Group Γ]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {L : Γ →* Module.End E V} {L₀ : Γ →* Module.End k W}
  {F : Diagram A L N O} {G : Diagram A L₀ N O}
  {f : Translation.Form E V} {f₀ : Translation.Form k W}
  {χ : Γ →* E} {χ₀ : Γ →* k} {p : V →+ W}
  [Finite E]

variable {red : Chart.Transition p f χ f₀ χ₀ L L₀}
  {charts : Chart.Family p (RingHom.ker red.ρ) f χ f₀ χ₀ F G}
  (D : MixedModel.Data red charts)


theorem reduce_left (x : F.X) (y : F.Y) :
    red.ρ (D.cups.P y x) =
      reducedTrace A red.surj D.tr
        (RawFibre.left A f₀ L₀ (two A p y.val) (one A p x.val)) := by
  rw [D.left, ← reducedTrace_spec A red.surj D.tr, left_map A red.act red.pair]

include D in
theorem closed_left (x : F.X) (y : F.Y)
    (hx : F.differential₁ x ∈ RingHom.ker red.ρ • (⊤ : Submodule E F.Y))
    (hy : charts.tail.g y = 0) :
    RawFibre.left A f₀ L₀ (two A p y.val) (one A p x.val) ∈ Z A χ₀ N O := by
  letI := RingHom.ker_isMaximal_of_surjective red.ρ red.surj
  let low := fun v => (charts v).low
  let terms := diagram_terms F G red.onto D.kernel (fun v => (charts v).positive)
  exact ExcisionTrace.closed_left D.sim₀ G (fun v => (charts v).good₀)
    ⟨_,terms.reduce y⟩ (upper_zero A red.act ((charts.tail.criterion y).mp hy))
    ⟨_,reduce_one F G low x⟩ ((reduce_cycle F G low D.nil.choose_spec
      (fun v => (charts v).terms) D.ker red.act x).mpr hx)

variable {R U : Type*} [CommRing R] [StarRing R] [Finite R]
  [AddCommGroup U] [Module R U] {L' : Γ →* Module.End R U}
  {H : Diagram A L' N O} {f' : Translation.Form R U} {χ' : Γ →* R} {q : U →+ W}
  {red' : Chart.Transition q f' χ' f₀ χ₀ L' L₀}
  {charts' : Chart.Family q (RingHom.ker red'.ρ) f' χ' f₀ χ₀ H G}
  (D' : MixedModel.Data red' charts')

/-- A condition on scalar local cocycles alone. -/
def Agree : Prop :=
  ∀ w : ∀ v, ScalarRealization.cycles (χ₀.comp (A.loc v)) (O v),
    reducedTrace A red'.surj D'.tr (0,fun v => (w v).val) =
    reducedTrace A red.surj D.tr (0,fun v => (w v).val)

variable {φ : E →+* R} {r : V →+ U} (C : FibreMorphism.Data F H φ r)

theorem cup_agreement (van : Vanishing χ₀ N) (norm : D.Agree D')
    (sq : ∀ v, q (r v) = p v) (x : F.X) (y : F.Y)
    (hx : F.differential₁ x ∈ RingHom.ker red.ρ • (⊤ : Submodule E F.Y))
    (hy : charts.tail.g y = 0) :
    red'.ρ (D'.cups.P (C.two y) (C.one x)) = red.ρ (D.cups.P y x) := by
  have e : one A q (C.one x).val = one A p x.val := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext g; exact sq _
    · funext v g; exact sq _
    · funext v; exact sq _
  have h : two A q (C.two y).val = two A p y.val := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext g a; exact sq _
    · funext v g a; exact sq _
    · funext v g; exact sq _
  rw [D'.reduce_left,D.reduce_left,e,h]
  obtain ⟨w,hw⟩ := Compact.reduce van F.loc (D.closed_left x y hx hy)
  have a := zero_on_B D.kill₀ hw
  have b := zero_on_B D'.kill₀ hw
  rw [map_sub,sub_eq_zero] at a b
  exact b.trans ((norm w).trans a.symm)

end Selmer.MixedModel.Data
#print axioms Selmer.MixedModel.Data.cup_agreement
