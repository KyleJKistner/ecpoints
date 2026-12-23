import MRField.Release.ScoutResidualPair

/-!
# Orthogonality at the actual marked places

Each point used to define a condition can be a different choice of
embedding from the one archived in the global reciprocity theorem.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Filter Topology Function Module
open scoped Classical

variable {B : IntermediateField ℚ ℂ} [NumberField B] {p : ℕ} [Fact p.Prime]
    {H : Type} [AddCommGroup H] [Module (ZMod p) H]
    (a : GK B →* H ≃ₗ[ZMod p] H)
local notation "k" => ZMod p
local notation "D" => Dual k H
local notation "χ₀" => tateLine B p
local notation "id₀" => MonoidHom.id (GK B)

variable (odd : 2 < p) {N : Subgroup (GK B)} {E : Set (FinPlace B)}
    {J : Finset Point} {W : Submodule (ZMod p) (GK B → Dual (ZMod p) H)}
    (w : Relaxed a N E J W) (uniq : Set.InjOn (site B) J)

def quiet_outside (E : Set (FinPlace B)) (J : Finset Point) (x : GK B → H) : Prop :=
  ∀ v ∉ E, v ∉ site B '' (J : Set Point) → ∀ g ∈ inertiaGroup v, x g = 0

include uniq in
theorem sum_marks (u : (absoluteConditions B p).H2)
    (hu : Supported (site B '' (J : Set Point)) u) :
    ∑ v : J, evaluate v.val.2 odd u = 0 := by
  let A := site B '' (J : Set Point)
  let e : (J : Set Point) ≃ A := Equiv.Set.imageOfInjOn (site B) _ uniq
  let _ := Fintype.ofEquiv _ e
  let f : A → k := fun v => evaluate (pointAt v.val) odd u
  have eq (v : J) : evaluate v.val.2 odd u = f (e v) :=
    Mark.evaluate_at v.val.2 odd u
  refine Eq.trans (Finset.sum_congr rfl (fun v _ => eq v)) ?_
  exact (Equiv.sum_comp e f).trans (absolute_sum A odd u hu)

include w uniq in
theorem reciprocity {x : GK B → H} (hx : primal a id₀ x) (out : quiet_outside E J x)
    {y : GK B → D} (hy : y ∈ W) :
    ∑ v : J, localPairing v.val odd y (localize v.val x) = 0 := by
  let z := globalClass a hx (w.crossed y hy)
  have supp : Supported (site B '' (J : Set Point)) z := by
    apply supported_cup
    intro v hv
    by_cases he : v ∈ E
    · exact Or.inl (w.strict y hy v he)
    · exact Or.inr ⟨out v he hv,w.quiet y hy v he hv⟩
  exact (Finset.sum_congr rfl (fun v _ => on_global a v.val odd (w.crossed y hy) hx)).trans
    (sum_marks odd uniq z supp)

end MRScout.Residual
#print axioms MRScout.Residual.quiet_outside
#print axioms MRScout.Residual.sum_marks
#print axioms MRScout.Residual.reciprocity
