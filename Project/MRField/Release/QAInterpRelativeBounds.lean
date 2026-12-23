import MRField.Release.QAInterpOffset

/-! The input and the final realization may be different sublattices
of one ambient space. Only the relative depth of the input in the
target matters, including for a scaled embedding on the dual side. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 8600
namespace QAInterp
open MRField Orbit SAV MRScout.Lattice MRChecks.Power Finset
open scoped Classical

namespace Cut.Marked
variable {k : Type} [Field k] [NumberField k] {p t m l M h e n a q : ℕ} [hp : Fact p.Prime]
    {F : Grid k p m t l M} {u v : Fin l → Fin M} {b : Bool}
    {V U : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    [AddCommGroup U] [Module (Coeff.O p t) U]
    {ρ : GK k →* Module.End (Coeff.O p t) V}
    {x : Finset (Fin l) → GK k → V} {c : V}
    {j : Fin l} {J : Finset (Fin l)} {C : Cut F u v b ρ x c j J}
    {w : Dig (Coeff.pi p t) n V} {g₀ g₁ : GK k}
    (old : C.Marked j (u j) g₀ w) (fresh : C.Marked j (v j) g₁ w)
local notation "π" => Coeff.pi p t
local notation "D" => insert j J
local notation "σ" => actSign p t b

variable {A : AbVar k} {W : Type} [AddCommGroup W] [Module (Coeff.O p t) W]
    (input : V →ₗ[Coeff.O p t] W) (f : W →ₗ[Coeff.O p t] Trace A p t)
    (inc : U →ₗ[Coeff.O p t] W)
    {N : Type} [AddCommGroup N] {E : AddMonoid.End N}
    {β : DiscreteAction (GK k) N}
    {s : Scale (Primary.operator p (Change.D A p t k)) E e}
    {r : QACorner.Readings (Coeff.pi p t) U E}
    {I : QACorner.Grid.Interpolant A F u v b j J}
    (adj : QACorner.Grid.Adjustment I β s r (e+h))
local notation "η" => atVertex F u v b D
local notation "lc" => QACorner.Grid.lc F u v b D
local notation "ram" => ramified p t (pointAction A k) η lc
local notation "pr" => QACorner.Readings.project (QACorner.Grid.trace A p t) r ram s
  (QACorner.Grid.Adjustment.full adj) (QACorner.Grid.Adjustment.sep adj)

include old fresh in
theorem relative_bounds (many : J.Nonempty)
    (vx : I.x = fun S g => f (input (x S g))) (sh : I.shift = f (input c))
    (inside : ∀ y, π^a • input y ∈ LinearMap.range inc)
    (ret : ∀ y, pr (f (inc y)) = π^e • y)
    (recorded : h + #J + a ≤ n) (enough : h+1+a ≤ q) (hq : q ≤ n)
    (norm : c = multiplier p t b • representative (truncate q w)) :
    QACorner.Grid.MarkBounds adj g₀ g₁ := by
  have sub : ({j} : Finset (Fin l)) ⊂ D := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr (mem_insert_self _ _),?_⟩
    intro he
    have eq := congrArg card he
    rw [card_singleton,card_insert_of_notMem C.out] at eq
    exact many.card_pos.ne' (by omega)
  have pay {d m₀ : ℕ} (hd : d+a ≤ m₀) {z : V} (hz : z ∈ multiples π m₀ V) :
      pr (f (input z)) ∈ multiples π (e+d) U :=
    relative_precision input inc ((pr).comp f) inside ret hd hz
  refine ⟨?_,?_,fun S hs => ?_⟩
  · change pr (I.x ∅ g₀ - digit (rot F u v σ ∅ g₀) • I.shift) ∈ _
    rw [vx,sh,← map_smul f,← map_sub f,← map_smul input,← map_sub input]
    exact pay (by omega : h+a ≤ q) (old.active_residue hq norm ∅
      (Finset.ssubset_of_subset_of_ssubset (empty_subset _) sub) (by simp [vertex]))
  · change pr (I.x {j} g₁ - digit (rot F u v σ {j} g₁) • I.shift) ∈ _
    rw [vx,sh,← map_smul f,← map_sub f,← map_smul input,← map_sub input,Nat.add_assoc e h 1]
    exact pay enough (fresh.active_residue hq norm {j} sub (by simp [vertex]))
  rw [vx,← map_sub f,← map_sub input,Nat.add_assoc e h]
  exact pay recorded (old.common_residue S hs)


end Cut.Marked
end QAInterp
#print axioms QAInterp.Cut.Marked.relative_bounds
