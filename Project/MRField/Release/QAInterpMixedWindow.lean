import MRField.Release.QAInterpMixedPlaces
import MRField.Release.QAInterpInclusionProjection
import MRField.Release.QAInterpInclusionScale
import MRField.Release.QACornerTransfer

/-! The window for a realized table costs only the inclusion from
the chosen §4 lattice to the lattice used for the upper cochains. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 9300
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField Orbit MRField.LiftGap MRScout.Lattice SAV MRChecks.Power Finset
open scoped Classical
namespace Mixed
theorem change_rules {U M G : Type} [AddCommGroup U] [AddCommGroup M] [Group G] [TopologicalSpace G]
    {p t : ℕ} [Fact p.Prime] [Module (Coeff.O p t) U] {n : ℕ}
    {D : AddMonoid.End M} {ρ : DiscreteAction G M}
    {V : Type} {H : V → Type} {τ : ∀ i, H i → G}
    {d : ∀ i, QACorner.LocalRule D (H i)}
    {q : QACorner.Readings (Coeff.pi p t) U D}
    {P : ∀ i, Submodule (Coeff.O p t) (H i → U)}
    (h : Valid τ d q P ρ n) (rules : ∀ i, QACorner.LocalRule D (H i))
    (e : ∀ i, rules i = d i) : Valid τ rules q P ρ n := by
  rw [funext e]
  exact h
end Mixed

namespace Working.Inclusion
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
    {p t m l M h : ℕ} [hp : Fact p.Prime] {P : QADuality.Piece A p t} {L : Working P}
    {U : Type} [AddCommGroup U] [Module (Coeff.O p t) U] (B : L.Inclusion U)
    (φ : GK k →* Indices p t) (hc : IsLocallyConstant φ)
    (o e : QACorner.Point) (S : Set (Site k))
local notation "pl" => QACorner.Point.place k
local notation "points" => QACorner.Point.places k o e
local notation "τ" => (fun i : ↥points =>
  (QACorner.Point.map k (Subtype.val i) : QACorner.Point.group k (Subtype.val i) → SAV.GK k))

def compare : Compare (L.parameter φ hc points)
    (QACorner.LocalRule.parameter (B.action φ hc) τ (fun i => B.localRule φ hc i.val)
      (B.commutes φ hc)) B.loss :=
  QACorner.LocalRule.compare τ (fun i => L.localRule φ hc i.val) (L.commutes φ hc)
    B.index.scale (B.carries φ hc) L.exhausts (fun i => B.return_preserves φ hc i.val)

theorem valid (ho : pl o ∈ S) (he : pl e ∈ S) (clean : Mixed.Clean A φ S) (n : ℕ) :
    Mixed.Valid (H := fun i : ↥points => QACorner.Point.group k i.val) τ (fun i => B.localRule φ hc i.val) B.digits
      (fun i => Mixed.tests A φ hc B.scale B.digits S i.val) (B.action φ hc) n := by
  exact Mixed.change_rules
    (Mixed.valid A φ hc B.scale (B.full_carries φ hc) B.digits S o e ho he clean B.separates n)
    (fun i => B.localRule φ hc i.val) (fun i => B.local_projected φ hc i.val)

variable {F : Grid k p m t l M} {u v : Fin l → Fin M} {side : Bool}
    {j : Fin l} {J : Finset (Fin l)} {c : L.space}
    {x : Finset (Fin l) → GK k → L.space}
    {T : Cut F u v side L.rep x c j J}
    {Z : QACorner.Facets (Coeff.pi p t) j J (GK k) U}
    (R : T.Realizes B.inc B.rep h Z)
local notation "ψ" => atVertex F u v side (insert j J)
local notation "lc" => signed_lc _ _ _
local notation "op" => L.parameter ψ lc points

def window (ho : pl o ∈ S) (he : pl e ∈ S) (clean : Mixed.Clean A ψ S)
    [Finite (op).ker] {r N : ℕ} (gap : MRChecks.Windows.free (lengths op) r N)
    (enough : B.loss + (1+(#J+1)) ≤ N) (room : r+B.loss+2 ≤ #J) :
    (B.projection R).Window o e (Mixed.tests A ψ lc B.scale B.digits S) :=
  Mixed.window B.digits (B.commutes ψ lc) (B.compatible R) o e (B.localRule ψ lc)
    (Mixed.tests A ψ lc B.scale B.digits S) B.complete (B.valid ψ lc o e S ho he clean (#J))
    op (B.compare ψ lc o e) gap enough room

end Working.Inclusion
end QAInterp
#print axioms QAInterp.Mixed.change_rules
#print axioms QAInterp.Working.Inclusion.compare
#print axioms QAInterp.Working.Inclusion.valid
#print axioms QAInterp.Working.Inclusion.window
