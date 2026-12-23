import MRField.FaceDigits

/-! Decoding at fitted faces. This argument also applies to the
new face in replacement, which need not belong to the original
support table. We only use its two integral lifts. -/
noncomputable section
set_option autoImplicit false
namespace QAProbe.Ledger
open MRField.FinitePair MRChecks.Power MRChecks.Scored
variable {k l p colors : ℕ} [Fact p.Prime] {L R M N G : Type}
    [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {π : R} {D : Data π l k colors L M N} {t : Table k L} {c : Fin colors}
    {B : Set (Fin k)} {H : Finset (Fin k)} {z : L}
    {x : G → D.P t c B} {y : G → D.Q t c B}
    (W : D.Test t c B p)
    (actual : D.pairs c H z = decode (encode π l (fun g => (x g).val) (fun g => (y g).val)))
include actual

theorem present (g : G) : (W.x.val (x g), W.y.val (y g)) ∈ W.read H z := by
  refine ⟨x g,y g,?_,rfl⟩
  rw [actual]
  exact MRField.FinitePair.present π l _ _ g

theorem image (a : depth D.left t) (b : depth D.right t) :
    W.read H z = Set.range (fun g => (W.x.val (x g), W.y.val (y g))) := by
  apply Set.ext
  intro r
  constructor
  · rintro ⟨u,v,h,rfl⟩
    rw [actual] at h
    obtain ⟨g,hg,hg'⟩ := read_back h
    exact ⟨g,Prod.ext (reduction_eq W.x (floor _ _ a c B) (x g) u hg)
      (reduction_eq W.y (floor _ _ b c B) (y g) v hg')⟩
  rintro ⟨g,rfl⟩
  exact present W actual g

end QAProbe.Ledger
#print axioms QAProbe.Ledger.present
#print axioms QAProbe.Ledger.image
