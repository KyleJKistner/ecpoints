import Bridge.PowerReplacementSingle
import Bridge.PowerReplacementStrip

/-!
# A single old support controls all the recording fields

The product below contains only effective nonbad primes that are
already visible. Even the subfields of the current class recording
fields have exterior discriminant radical dividing that same product.
Every possible choice at the next position is unramified for the old
classes, including choices not used in the given row.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}

namespace Assignment
variable (A : Assignment E p d) (T : Set Nat.Primes)

/-- Product of all nonbad effective primes that are already visible. -/
def product := ∏ q ∈ A.outside T, q.val

theorem unram {x : residualH1 E p} (hx : x ∈ A.space T) {q : Nat.Primes}
    (h : q ∉ A.seen T) : restrictAt E p q x ∈ unramifiedAt E p q := by
  have he := (mem_withConditions E p _ x).mp hx q
  rwa [condition,dite_eq_right h] at he

theorem off {x : residualH1 E p} (hx : x ∈ A.space T) {q : Nat.Primes}
    (h : ¬bad E p q) (nd : ¬ q.val ∣ A.product T) :
    restrictAt E p q x ∈ unramifiedAt E p q := by
  apply A.unram T hx
  intro hv
  have mem := (A.mem_outside T q).mpr ⟨hv.2.resolve_left h,hv.1⟩
  exact nd (Finset.dvd_prod_of_mem (fun r : Nat.Primes => r.val) mem)

variable (S : Finset Nat.Primes) (covers : ∀ q, bad E p q → q ∈ S)

include covers in
theorem support (n : ℕ) (z : Cycle E p) (hz : Split.cls E p z ∈ A.space T)
    (K : IntermediateField ℚ QB) [NumberField K] (hk : K ≤ Split.upper E p n z) :
    let D := levelD E p n 1
    Discriminant.radical S K ∣ A.product T ∧
      (discr K).natAbs ≤ (D.factorial * ∏ r ∈ S, r.val) ^ D * (Discriminant.radical S K) ^ D := by
  have good (q) (hq : q ∉ S) : ¬ bad E p q := fun h => hq (covers _ h)
  have hr (q) (hq : q ∉ S) (g) (hg : g ∈ inertia q) : residual E p (North.loc q g) = 1 :=
    residual_unram E p q (fun e => good _ hq (.inl e))
      (by_contra fun hn => good _ hq (.inr hn)) hg
  have hu (q) (hq : q ∉ S) (nd : ¬ q.val ∣ A.product T) : UnramClass E p q z :=
    (restrictAt_unramified E p q z).mp (A.off T hz (good q hq) nd)
  simpa only [Fintype.card_unit] using level_support E p (Split.singleton E p z) n S
    (covers _ (.inl rfl)) hr (A.product T) (fun q hq nd _ => hu q hq nd) K hk

end Assignment

namespace Draw
variable (D : Draw E p d m)

def product (i : ℕ) := D.A.product (D.future i)

theorem next_product (i : Fin m) :
    D.product (i.val+1) = (D.place i).val * D.product i.val := by
  unfold product Assignment.product
  rw [D.outside_step,Finset.prod_insert]
  intro h
  exact ((D.A.mem_outside _ _).mp h).2 ⟨i,le_rfl,rfl⟩

theorem unram (i : Fin m) {x : residualH1 E p} (hx : x ∈ D.current i.val) :
    restrictAt E p (D.place i) x ∈ unramifiedAt E p (D.place i) :=
  D.A.unram _ hx (fun h => h.1 ⟨i,le_rfl,rfl⟩)

end Draw
open Positions
namespace Intervals
variable {X : Fin m → Type} [∀ i, Fintype (X i)] (B : Intervals E p d m X)

theorem unram (i : Fin m) (y : Row X) {x : residualH1 E p}
    (hx : x ∈ (B.draw y).current i.val) (a : X i) :
    restrictAt E p (B.prime i a) x ∈ unramifiedAt E p (B.prime i a) := by
  let z := (exchange X i).reset y a
  have h : x ∈ (B.draw z).current i.val := by rw [B.space_eq i.isLt.le (unchanged y i a)]; exact hx
  have eq : (B.draw z).place i = B.prime i a :=
    (B.location z i).trans (congrArg (B.prime i) ((exchange X i).get y a))
  have u := (B.draw z).unram i h
  rwa [eq] at u

end Intervals
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Assignment.support
#print axioms ECPoints.PowerLocal.Replacement.Draw.next_product
#print axioms ECPoints.PowerLocal.Replacement.Intervals.unram
