import MRField.Release.ScoutBound

/-!
# Testing one coordinate at a time

A difference of two spikes belongs to the trace kernel. Its product
pairing is exactly evaluation against the corresponding translated
difference in one coordinate.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
namespace MRScout.Test
open MRField Orbit MRScout.Normal Function
open scoped Classical
variable {M Z C : Type} [AddCommGroup M] [AddCommGroup Z] [CommGroup C] [Fintype C]
    {H : Subgroup C} {n : ℕ} {b : M → M → Z}

def spike (i : C) (z : M) (j : C) : M := if j = i then z else 0

def column (t : H) (i : C) (z : M) : integral H M :=
  ⟨fun j => spike i z j - spike i z (t.val * j),by
    simpa only [Pi.neg_def,neg_sub] using (integral H M).neg_mem (difference H (spike i z) t)⟩

theorem column_kill (t : H) (i : C) {z : M} (hz : n • z = 0) :
    n • column t i z = 0 := by
  apply Subtype.ext
  funext j
  change n • (spike i z j - spike i z (t.val * j)) = 0
  have e (k : C) : n • spike i z k = 0 := by simp [spike,apply_ite (n • ·),hz]
  rw [smul_sub,e,e,sub_zero]

theorem opposite (hb : Form n b) : Form n (fun x y => b y x) :=
  ⟨fun x y z hx hy hz => hb.right z x y hz hx hy, fun x y z hx hy hz => hb.left y z x hy hz hx⟩

theorem subtract (hb : Form n b) {u v w : M}
    (hu : n • u = 0) (hv : n • v = 0) (hw : n • w = 0) :
    b (u - v) w = b u w - b v w := by
  apply eq_sub_of_add_eq
  rw [← hb.left _ _ _ (by rw [smul_sub,hu,hv,sub_zero]) hv hw,sub_add_cancel]

theorem test (hb : Form n b) (t : H) (i : C) (z : M) (x : integral H M)
    (hz : n • z = 0) (hx : n • x = 0) :
    total b (column t i z) x = b z (x.val i - x.val (t.val⁻¹ * i)) := by
  have e (j : C) : n • spike i z j = 0 := by simp [spike,apply_ite (n • ·),hz]
  have expand (j : C) :
      b ((column t i z).val j) (x.val j) =
        b (spike i z j) (x.val j) - b (spike i z (t.val * j)) (x.val j) :=
    subtract hb (e j) (e _) (coord hx j)
  have single (g : C → C) : ∑ j, b (spike i z j) (x.val (g j)) = b z (x.val (g i)) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [spike]
    · intro j _ hji
      rw [spike,ite_eq_right hji,← sub_self z,subtract hb hz hz (coord hx _),sub_self]
  have reindex : ∑ j, b (spike i z (t.val * j)) (x.val j) =
      ∑ j, b (spike i z j) (x.val (t.val⁻¹ * j)) := by
    simpa only [Equiv.coe_mulLeft,inv_mul_cancel_left] using
      Equiv.sum_comp (Equiv.mulLeft t.val) (fun j => b (spike i z j) (x.val (t.val⁻¹ * j)))
  rw [total]
  simp_rw [expand]
  rw [Finset.sum_sub_distrib,reindex,single (fun i => i),single (fun j => t.val⁻¹ * j)]
  exact (subtract (opposite hb) (coord hx i) (coord hx _) hz).symm

variable (p a : ℕ) [Fact p.Prime]
def turn : LastStep p a :=
  ⟨rot p a, by rw [last_group p a];exact Subgroup.mem_zpowers _⟩

end MRScout.Test
#print axioms MRScout.Test.test
