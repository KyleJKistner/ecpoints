import MRField.Release.QAProbeScaled

/-! Local constancy of the entire old polynomial action and crossed
cochain. The lattice has no topology in these proofs. Only digits of a
lift to the original trace and the finite-order rotations are needed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6400
namespace QAProbe
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions MRChecks.Cochains MRChecks.Primitive
open Panel MRField.Orbit
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

local notation "G₀" => GK (Arch.number k)

namespace Panel
variable (F) (j : Fin l) (ht : t ≤ m) (sign : Bool) (u v : F.Vertex)

theorem turn_lc : IsLocallyConstant (turnAt F j ht sign u) :=
  (signed_lc sign (F.χ u) (layer_order F j ht u)).comp Inv.inv

theorem slope_lc (i : Fin l) :
    IsLocallyConstant (fun g => slopeAt F j ht sign u v g i) :=
  ((turn_lc F j ht sign (face F u v {i})).comp₂ (turn_lc F j ht sign u)
    (fun x y => QAInterp.digit (x/y))).comp_continuous (Arch.continuous_back k)

theorem original_level (x : Trace A p t) (n : ℕ) :
    IsLocallyConstant (fun g => (original F j ht sign u g x).val n) :=
  ((turn_lc F j ht sign u).comp₂ (action_level A x n)
    (fun a y => scalar p t a • y)).comp_continuous (Arch.continuous_back k)

end Panel

open MRChecks.Action

theorem act_ext {R Y ι : Type} [CommRing R] [AddCommGroup Y] [Module R Y] [DecidableEq ι]
    {a b : ι → R} (d : List ι) (h : ∀ i ∈ d, a i = b i) (f : Finset ι → Y) :
    act 0 a d f = act 0 b d f := by
  induction d with
  | nil => rfl
  | cons i d ih =>
    rw [act,act,h i List.mem_cons_self,ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

namespace Side.Scale.Along
variable {V : Type} [AddCommGroup V] {j : Fin l} {B : Finset (Fin l)}
    {X : Side (GK (Arch.number k)) (Coeff.pi p t) p j B V} {L : X.Scale A}
    {ht : t ≤ m} {sign : Bool} {shift : Trace A p t} {u v : F.Vertex}
    {R : Digit p t (MRField.Geom A) V}
    (H : L.Along F ht sign shift u v R)

include H in
theorem base_lc (y : X.box.U) :
    IsLocallyConstant (fun g => X.box.red (X.box.base g y)) := by
  obtain ⟨n,x,hx⟩ := L.full y
  have kill (a : X.box.U) : X.box.red (Coeff.pi p t • a) = 0 := by
    rw [map_smul,X.box.killed]
  let d := Digit.cleared L.f n X.box.red.toAddMonoidHom X.box.regular kill
  have eq (g : G₀) : X.box.red (X.box.base g y) = d.read (original F j ht sign u g x) := by
    symm
    apply Digit.cleared_eq
    rw [← H.action,hx,map_smul]
  simp_rw [eq]
  exact d.locally _ (original_level F j ht sign u x d.depth)

include H in
theorem action_lc (y : X.M) : IsLocallyConstant (fun g : G₀ => g • y) := by
  obtain ⟨w,rfl⟩ := Box.packed X.box X.sur y
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [eventually_all.mpr (fun i : Fin l => (slope_lc F j ht sign u v i).eventually_eq g),
    eventually_all.mpr (fun I : Finset (Fin l) => (H.base_lc (w I)).eventually_eq g)] with x hx hy
  have he : ∀ i ∈ B.toList, X.box.a x i = X.box.a g i := by
    intro i hi
    rw [H.switches _ _ (mem_toList.mp hi),H.switches _ _ (mem_toList.mp hi),hx i]
  have eq : (fun I => X.box.red (X.box.base x (w I))) =
      (fun I => X.box.red (X.box.base g (w I))) := funext hy
  apply X.box.unique
  intro I hI
  rw [X.box.old_action x w _ hI,X.box.old_action g w _ hI,act_ext _ he,eq]

include H in
theorem cochain_lc : IsLocallyConstant X.cochain := by
  have hc (I : ↥B.powerset) : IsLocallyConstant (fun g => X.read (X.cochain g) I.val) := by
    simp_rw [H.coeff _ _ (mem_powerset.mp I.prop)]
    exact R.locally _ (old_level F j ht sign shift u v _ _)
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [eventually_all.mpr (fun i => (hc i).eventually_eq g)] with x hx
  exact X.unique _ _ fun I hI => hx ⟨I,mem_powerset.mpr hI⟩

end Side.Scale.Along
end QAProbe
#print axioms QAProbe.Panel.turn_lc
#print axioms QAProbe.Panel.slope_lc
#print axioms QAProbe.Panel.original_level
#print axioms QAProbe.act_ext
#print axioms QAProbe.Side.Scale.Along.base_lc
#print axioms QAProbe.Side.Scale.Along.action_lc
#print axioms QAProbe.Side.Scale.Along.cochain_lc
