import MRField.Release.QAInterpNativeAdjustment
import MRField.Release.QACornerMarkBounds

/-! Precision at the two distinguished options. The projection needs
a depth bound only on the image of the input lattice. The scaling of
the projector cancels from every requested recording depth. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 8600
namespace QAInterp
open MRField Orbit SAV MRScout.Lattice MRChecks.Power Finset
open scoped Classical

section
variable {R V U : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup U] [Module R U] {π : R} {e a h n : ℕ}
    (inc : U →ₗ[R] V) (proj : V →ₗ[R] U)
    (inside : ∀ y, π^a • y ∈ LinearMap.range inc)
    (ret : ∀ y, proj (inc y) = π^e • y)

include inside ret in
theorem retraction_precision (budget : h+a ≤ n)
    {x : V} (hx : x ∈ multiples π n V) : proj x ∈ multiples π (e+h) U := by
  obtain ⟨y,hy⟩ := weaken π budget hx
  obtain ⟨u,hu⟩ := inside y
  refine ⟨u,?_⟩
  rw [hy,pow_add π h,mul_smul,← hu,map_smul,ret,smul_comm,pow_add π,mul_smul]

end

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

theorem active_residue {g : GK k} {i : Fin M} (mark : C.Marked j i g w)
    (hq : q ≤ n) (norm : c = multiplier p t b • representative (truncate q w))
    (S : Finset (Fin l)) (hs : S ⊂ D) (atS : vertex u v S j = i) :
    x S g - digit (rot F u v σ S g) • c ∈ multiples π q V := by
  obtain ⟨hr,hw⟩ := mark.active S hs atS
  rw [hr,norm,← mul_smul,digit_multiplier,one_smul]
  exact truncate_eq hq _ w hw

include old in
theorem common_residue (S : Finset (Fin l)) (hs : S ⊆ J) :
    x S g₀ - x ∅ g₀ ∈ multiples π n V := by
  have sub := Finset.ssubset_of_subset_of_ssubset hs (ssubset_insert C.out)
  have h₁ := (old.active S sub (by simp [vertex,notMem_mono hs C.out])).2
  have h₂ := (old.active ∅ (Finset.ssubset_of_subset_of_ssubset (empty_subset _) sub)
    (by simp [vertex])).2
  exact (Submodule.Quotient.eq _).mp (h₁.trans h₂.symm)

variable {A : AbVar k} (f : V →ₗ[Coeff.O p t] Trace A p t)
    (inc : U →ₗ[Coeff.O p t] V)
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
theorem native_bounds (many : J.Nonempty)
    (vx : I.x = fun S g => f (x S g)) (sh : I.shift = f c)
    (inside : ∀ y, π^a • y ∈ LinearMap.range inc)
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
      pr (f z) ∈ multiples π (e+d) U :=
    retraction_precision inc ((pr).comp f) inside ret hd hz
  refine ⟨?_,?_,fun S hs => ?_⟩
  · change pr (I.x ∅ g₀ - digit (rot F u v σ ∅ g₀) • I.shift) ∈ _
    rw [vx,sh,← map_smul f,← map_sub f]
    exact pay (by omega : h+a ≤ q) (old.active_residue hq norm ∅
      (Finset.ssubset_of_subset_of_ssubset (empty_subset _) sub) (by simp [vertex]))
  · change pr (I.x {j} g₁ - digit (rot F u v σ {j} g₁) • I.shift) ∈ _
    rw [vx,sh,← map_smul f,← map_sub f,Nat.add_assoc e h 1]
    exact pay enough (fresh.active_residue hq norm {j} sub (by simp [vertex]))
  rw [vx,← map_sub f,Nat.add_assoc e h]
  exact pay recorded (old.common_residue S hs)

end Cut.Marked
end QAInterp
#print axioms QAInterp.retraction_precision
#print axioms QAInterp.Cut.Marked.active_residue
#print axioms QAInterp.Cut.Marked.common_residue
#print axioms QAInterp.Cut.Marked.native_bounds
