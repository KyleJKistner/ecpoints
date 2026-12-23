import MRField.Release.QAInterpWorkingFirst

/-! One tame generator per place detects every prolongation on the
actual first quotient of any stable sublattice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 8300
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField Orbit MRChecks.Power
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Local
open scoped Classical

theorem crossed_conj_zero {G U : Type} [Group G] [TopologicalSpace G] [AddCommGroup U]
    {α : DiscreteAction G U} {z : G → U} (hz : α.crossed z) {a g : G}
    (he : z (a*g*a⁻¹) = 0) (fixed : α.act (a*g*a⁻¹) (z a) = z a) : z g = 0 := by
  have h := hz.2 (a*g*a⁻¹) a
  rw [inv_mul_cancel_right,hz.2 a g,he,fixed,zero_add] at h
  have zero : α.act a (z g) = 0 := add_left_cancel (h.trans (add_zero _).symm)
  calc
    z g = α.act a⁻¹ (α.act a (z g)) := by rw [← end_mul,← map_mul,inv_mul_cancel,map_one]; rfl
    _ = 0 := by rw [zero,map_zero]

namespace Working
variable {k : Type} [Field k] [NumberField k] {A : SAV.AbVar k} {p t : ℕ}
    [hp : Fact p.Prime] {P : QADuality.Piece A p t} (L : Working P)
    {φ : SAV.GK k →* Indices p t} {hc : IsLocallyConstant φ}
    {D : Marks k} {w : Site k}
    {x : SAV.GK k → L.space}
    (hz : (L.action φ hc).crossed (L.digits.value 1 ∘ x))
    (safe : Safe A p w.resPrime) (read : ReadsP p D w)
    (mark : L.digits.value 1 (x (D.τ w)) = 0)
local notation "α" => L.action φ hc
local notation "z" => L.digits.value 1 ∘ x
include hz safe read mark

theorem first_inertia : Ambient.inertiaRegion (D.emb w) k ≤ zeroGroup hz := by
  apply read _ (open_zeroGroup hz) _ mark
  rintro _ ⟨u,hu,rfl⟩
  have ok : Quiet A p ((Arch.group k).symm u) :=
    safe (D.emb w) _ (by rwa [MulEquiv.apply_symm_apply])
  exact (crossed_pow hz (fun a => L.first_fixed φ hc ok (x a)) p).trans (read_killed _ _)

theorem all_inertia {q : Nat.Primes} (ι : qbar →+* Qpbar q.val)
    (above : finPlace (Arch.number k) ι = w) :
    ∀ g ∈ Ambient.inertiaRegion ι k, L.digits.value 1 (x g) = 0 := by
  have chosen := L.first_inertia hz safe read mark
  obtain ⟨a,ha⟩ := exists_conjFrob (above.trans (D.above w).symm)
  rintro _ ⟨u,hu,rfl⟩
  let b := (Arch.group k).symm a
  let g := (Arch.group k).symm u
  have h : Arch.group k (b*g*b⁻¹) ∈ inertiaAt (Arch.number k) (D.emb w) := by
    unfold b g
    rw [map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
    exact (ha.inertia _).mp hu
  have he : (z) (b*g*b⁻¹) = 0 := chosen ⟨_,h,(Arch.group k).symm_apply_apply _⟩
  exact crossed_conj_zero hz he (L.first_fixed φ hc (safe (D.emb w) _ h) (x b))

theorem first_dec (atFrob : L.digits.value 1 (x (frob D w)) = 0) :
    ∀ g ∈ dec D w, L.digits.value 1 (x g) = 0 :=
  full_dec (zeroGroup hz) (hz.1.isClosed_fiber 0) (L.first_inertia hz safe read mark) atFrob

end Working
end QAInterp
#print axioms QAInterp.crossed_conj_zero
#print axioms QAInterp.Working.first_inertia
#print axioms QAInterp.Working.all_inertia
#print axioms QAInterp.Working.first_dec
