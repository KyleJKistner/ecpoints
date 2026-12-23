import MRField.Release.QAInterpMixedWindow
import MRField.Release.QACornerHybrid

/-! Native hybrid conditions on the two marked prolongations and
the standard prolongations elsewhere. The comparison uses only
the relative index from the chosen lattice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 9300
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField Orbit MRField.LiftGap MRScout.Lattice SAV MRChecks.Power Finset
open scoped Classical
namespace Mixed
theorem change_tests {U M G : Type} [AddCommGroup U] [AddCommGroup M] [Group G] [TopologicalSpace G]
    {p t : ℕ} [Fact p.Prime] [Module (Coeff.O p t) U] {n : ℕ}
    {D : AddMonoid.End M} {ρ : DiscreteAction G M}
    {V : Type} {H : V → Type} {τ : ∀ i, H i → G}
    {d : ∀ i, QACorner.LocalRule D (H i)}
    {q : QACorner.Readings (Coeff.pi p t) U D}
    {P : ∀ i, Submodule (Coeff.O p t) (H i → U)}
    (h : Valid τ d q P ρ n) (tests : ∀ i, Submodule (Coeff.O p t) (H i → U))
    (e : ∀ i, tests i = P i) : Valid τ d q tests ρ n := by
  rw [funext e]
  exact h

variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
    {p t b : ℕ} [hp : Fact p.Prime]
    (φ : GK k →* Indices p t) (hc : IsLocallyConstant φ)
    {N : Type} [AddCommGroup N] {E : AddMonoid.End N}
    (s : Scale (Primary.operator p (Change.D A p t k)) E b)
    {U : Type} [AddCommGroup U] [Module (Coeff.O p t) U]
    (q : QACorner.Readings (Coeff.pi p t) U E) (S R : Set (Site k))
    (o e : QACorner.Point)
local notation "pl" => QACorner.Point.place k

def Covers : Prop := ∀ w, w ∈ S ↔ w ∈ R ∨ w = pl o ∨ w = pl e

theorem keep (h : Covers S R o e) {i : QACorner.Point} (hi : i ∈ QACorner.Point.places k o e) :
    QACorner.Kummer.Keep R o e i ↔ pl i ∈ S := by
  rw [h]
  rcases hi with rfl|rfl|⟨v,vo,ve,rfl⟩
  · exact iff_of_true (.inr (.inl rfl)) (.inr (.inl rfl))
  · exact iff_of_true (.inr (.inr rfl)) (.inr (.inr rfl))
  unfold QACorner.Kummer.Keep
  have ho : QACorner.standard v ≠ o := fun eq => vo
    ((QACorner.Point.standard_place v).symm.trans (congrArg (QACorner.Point.place k) eq))
  have he : QACorner.standard v ≠ e := fun eq => ve
    ((QACorner.Point.standard_place v).symm.trans (congrArg (QACorner.Point.place k) eq))
  simp [QACorner.Point.standard_place,vo,ve,ho,he]

theorem conditions_eq (sep : q.Separates) (h : Covers S R o e)
    (i : ↥(QACorner.Point.places k o e)) :
    QACorner.Kummer.conditionsOn A φ hc R o e s q i.val = tests A φ hc s q S i.val := by
  by_cases hs : pl i.val ∈ S
  · exact (QACorner.Kummer.retained A φ hc R o e _ s q ((keep S R o e h i.prop).mpr hs)).trans
      (inside A φ hc s q S _ hs).symm
  rw [outside A φ hc s q S _ hs]
  apply Submodule.ext
  intro x
  exact QACorner.Kummer.outside_iff A φ hc R o e _ s q
    (mt (keep S R o e h i.prop).mp hs) sep

end Mixed

namespace Working.Inclusion
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
    {p t m l M h : ℕ} [hp : Fact p.Prime] {P : QADuality.Piece A p t} {L : Working P}
    {U : Type} [AddCommGroup U] [Module (Coeff.O p t) U] (B : L.Inclusion U)
    (φ : GK k →* Indices p t) (hc : IsLocallyConstant φ)
    (o e : QACorner.Point) (S R₀ : Set (Site k))
local notation "pl" => QACorner.Point.place k
local notation "points" => QACorner.Point.places k o e
local notation "τ" => (fun i : ↥points =>
  (QACorner.Point.map k (Subtype.val i) : QACorner.Point.group k (Subtype.val i) → SAV.GK k))

theorem hybrid_valid (cover : Mixed.Covers S R₀ o e) (clean : Mixed.Clean A φ S) (n : ℕ) :
    Mixed.Valid (H := fun i : ↥points => QACorner.Point.group k i.val) τ
      (fun i => B.localRule φ hc i.val) B.digits
      (fun i => QACorner.Kummer.conditionsOn A φ hc R₀ o e B.scale B.digits i.val)
      (B.action φ hc) n :=
  Mixed.change_tests (B.valid φ hc o e S ((cover _).mpr (.inr (.inl rfl)))
    ((cover _).mpr (.inr (.inr rfl))) clean n) _
    (Mixed.conditions_eq φ hc B.scale B.digits S R₀ o e B.separates cover)

variable {F : Grid k p m t l M} {u v : Fin l → Fin M} {side : Bool}
    {j : Fin l} {J : Finset (Fin l)} {c : L.space}
    {x : Finset (Fin l) → GK k → L.space}
    {T : Cut F u v side L.rep x c j J}
    {Z : QACorner.Facets (Coeff.pi p t) j J (GK k) U}
    (R : T.Realizes B.inc B.rep h Z)
local notation "ψ" => atVertex F u v side (insert j J)
local notation "lc" => signed_lc _ _ _
local notation "op" => L.parameter ψ lc points

def hybrid_window (cover : Mixed.Covers S R₀ o e) (clean : Mixed.Clean A ψ S)
    [Finite (op).ker] {r N : ℕ} (gap : MRChecks.Windows.free (lengths op) r N)
    (enough : B.loss + (1+(#J+1)) ≤ N) (room : r+B.loss+2 ≤ #J) :
    (B.projection R).Window o e (QACorner.Kummer.conditionsOn A ψ lc R₀ o e B.scale B.digits) :=
  Mixed.window B.digits (B.commutes ψ lc) (B.compatible R) o e (B.localRule ψ lc)
    (QACorner.Kummer.conditionsOn A ψ lc R₀ o e B.scale B.digits) B.complete
    (B.hybrid_valid ψ lc o e S R₀ cover clean (#J)) op (B.compare ψ lc o e) gap enough room

end Working.Inclusion
end QAInterp
#print axioms QAInterp.Mixed.change_tests
#print axioms QAInterp.Mixed.keep
#print axioms QAInterp.Mixed.conditions_eq
#print axioms QAInterp.Working.Inclusion.hybrid_valid
#print axioms QAInterp.Working.Inclusion.hybrid_window
