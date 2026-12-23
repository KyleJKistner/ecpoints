import MRField.Release.QACornerRule

/-! Changing only the integral test on raw cochains. Finite crossed
cochains still use the original local rule and the same Selmer operator. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
namespace QAInterp.Mixed
open MRField MRField.LiftGap Finset
open scoped Classical
variable {U M G : Type} [AddCommGroup U] [AddCommGroup M] [Group G] [TopologicalSpace G]
    {p t : ℕ} [Fact p.Prime] [Module (Coeff.O p t) U]
    {D : AddMonoid.End M} {ρ : DiscreteAction G M}
    {V : Type} {H : V → Type} (τ : ∀ i, H i → G)
    (d : ∀ i, QACorner.LocalRule D (H i))
    (q : QACorner.Readings (Coeff.pi p t) U D)
    (P : ∀ i, Submodule (Coeff.O p t) (H i → U))

structure Valid (ρ : DiscreteAction G M) (n : ℕ) : Prop where
  contains : ∀ i, q.condition (d i) ≤ P i
  enter : ∀ i (z : G → M), ρ.crossed z → (∀ g, (D^n) (z g) = 0) →
    ∀ u ∈ P i, (∀ g, z (τ i g) = q.value n (u g)) → z ∘ τ i ∈ (d i).test

variable {τ d q P} {n : ℕ}

def space (L : ρ.stable D) (complete : q.Complete) (m : ℕ) (h : Valid τ d q P ρ n) :
    q.Space ρ τ P n m where
  allowed := QACorner.LocalRule.allowed ρ τ d
  E := QACorner.LocalRule.parameter ρ τ d L
  pointwise _ _ := rfl
  enter z hz kill lift := by
    refine ⟨hz,fun i => ?_⟩
    obtain ⟨u,hu,he⟩ := lift i
    exact h.enter i z hz kill u hu he
  crossed _ h := h.1
  finite z hz kill i := by
    obtain ⟨u,hu,he⟩ := q.finite (d i) complete (hz.2 i) (fun g => kill (τ i g))
    exact ⟨u,h.contains i hu,he⟩

theorem ordinary (τ : ∀ i, H i → G) (d : ∀ i, QACorner.LocalRule D (H i))
    (q : QACorner.Readings (Coeff.pi p t) U D) (ρ : DiscreteAction G M) (n : ℕ) :
    Valid τ d q (fun i => q.condition (d i)) ρ n where
  contains _ := le_rfl
  enter i z _ _ u hu e := by
    rw [show z ∘ τ i = q.value n ∘ u from funext e]
    exact hu n

section
variable {K : Type} [Field K] [NumberField K] {ι : Type} [DecidableEq ι]
    {a : ι} {J : Finset ι} {α : DiscreteAction (SAV.GK K) M}
    {F : QACorner.Facets (Coeff.pi p t) a J (SAV.GK K) U}
    (q : QACorner.Readings (Coeff.pi p t) U D) (L : α.stable D)
    (compat : q.Compatible F α) (o e : QACorner.Point)
    (rules : ∀ i, QACorner.LocalRule D (QACorner.Point.group K i))
    (tests : QACorner.Point.Conditions K (Coeff.O p t) U)
local notation "height" => (1+(#J+1))

def window (complete : q.Complete)
    (h : Valid (fun i : ↥(QACorner.Point.places K o e) =>
      (QACorner.Point.map K i.val : QACorner.Point.group K i.val → SAV.GK K))
      (fun i => rules i.val) q (fun i => tests i.val) α (#J))
    {W : Type} [AddCommGroup W] (op : AddMonoid.End W) [Finite op.ker]
    {b r N : ℕ} (cmp : Compare op
      (QACorner.LocalRule.parameter α (fun i : ↥(QACorner.Point.places K o e) =>
      (QACorner.Point.map K i.val : QACorner.Point.group K i.val → SAV.GK K))
      (fun i => rules i.val) L) b)
    (gap : MRChecks.Windows.free (lengths op) r N)
    (enough : b+height ≤ N) (room : r+b+2 ≤ #J) :
    (q.projection L compat).Window o e tests where
  readings := q
  action := compat
  same := rfl
  space := space L complete height h
  W := W
  parameter := op
  cost := b
  lower := r
  upper := N
  comparison := cmp
  gap := gap
  enough := enough
  room := room
end
end QAInterp.Mixed
#print axioms QAInterp.Mixed.space
#print axioms QAInterp.Mixed.ordinary
#print axioms QAInterp.Mixed.window
