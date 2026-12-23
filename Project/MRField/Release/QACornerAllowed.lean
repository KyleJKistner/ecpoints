import MRField.Release.QACornerConditions

/-! Canonical construction of the allowed cochain group and its local
comparison maps from the place-wise tests. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
namespace QACorner
open MRField

namespace LocalRule
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {D : AddMonoid.End M} (ρ : DiscreteAction G M)
    {Place : Type} {A : Place → Type} (τ : ∀ v, A v → G) (d : ∀ v, LocalRule D (A v))

def allowed : AddSubgroup (G → M) where
  carrier := {x | x ∈ ρ.cycles ∧ ∀ v, x ∘ τ v ∈ (d v).test}
  zero_mem' := ⟨ρ.cycles.zero_mem,fun v => (d v).test.zero_mem⟩
  add_mem' hx hy := ⟨ρ.cycles.add_mem hx.1 hy.1,
    fun v => (d v).test.add_mem (hx.2 v) (hy.2 v)⟩
  neg_mem' hx := ⟨ρ.cycles.neg_mem hx.1,fun v => (d v).test.neg_mem (hx.2 v)⟩

def parameter (L : ρ.stable D) : AddMonoid.End (allowed ρ τ d) where
  toFun x := ⟨pointwise D x.val,ρ.mapped L x.property.1,
    fun v => (d v).closed _ (x.property.2 v)⟩
  map_zero' := Subtype.ext (map_zero (pointwise D))
  map_add' x y := Subtype.ext (map_add (pointwise D) x.val y.val)

variable {p t : ℕ} [Fact p.Prime]
    {U : Type} [AddCommGroup U] [Module (Coeff.O p t) U]
    (q : Readings (Coeff.pi p t) U D)

def space (L : ρ.stable D) (complete : q.Complete) (n m : ℕ) :
    q.Space ρ τ (fun v => q.condition (d v)) n m where
  allowed := allowed ρ τ d
  E := parameter ρ τ d L
  pointwise _ _ := rfl
  enter := by
    intro w hw _ h
    refine ⟨hw,fun v => ?_⟩
    obtain ⟨u,hu,eu⟩ := h v
    rw [show w ∘ τ v = q.value n ∘ u from funext eu]
    exact hu n
  crossed _ hw := hw.1
  finite w hw k v := q.finite (d v) complete (hw.2 v) (fun g => k (τ v g))

end LocalRule
end QACorner
#print axioms QACorner.LocalRule.parameter
#print axioms QACorner.LocalRule.space
