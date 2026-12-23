import MRField.Release.ScoutLatOrder
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Order.Zorn

/-!
# A cyclotomic relation makes a one-pair extension an order-p step

If C z belongs to a C-stable subgroup H, then the class of z in the
quotient is fixed by 1+C. The cyclotomic sum on that class is p z.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 5500
namespace MRScout.Lattice.Graph
open MRField MRScout.Tower Function
open scoped Classical
variable {M N Z W : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup W]
  {D : AddMonoid.End M} {E : AddMonoid.End N} {F : AddMonoid.End W} {l t c r : ℕ}
variable {p a : ℕ}

def pair (D : AddMonoid.End M) (E : AddMonoid.End N) : AddMonoid.End (M × N) :=
  D.prodMap E

theorem relation (hd : poly p a D = 0) (he : poly p a E = 0) :
    poly p a (pair D E) = 0 := by
  apply AddMonoidHom.ext
  intro z
  apply Prod.ext
  · have h := poly_map p a (AddMonoidHom.fst M N)
      (D := pair D E) (E := D) (fun _ => rfl) z
    rw [hd] at h
    exact h
  · have h := poly_map p a (AddMonoidHom.snd M N)
      (D := pair D E) (E := E) (fun _ => rfl) z
    rw [he] at h
    exact h

theorem step {H : AddSubgroup M} (stable : ∀ x ∈ H, D x ∈ H)
    (hd : poly p a D = 0) {x : M} (hx : D x ∈ H) : p • x ∈ H := by
  let q := QuotientAddGroup.mk' H
  have inc (n : ℕ) : ((D+1)^n) x - x ∈ H := by
    induction n with
    | zero => rw [pow_zero,AddMonoid.End.one_apply,sub_self];exact H.zero_mem
    | succ n ih =>
      rw [pow_succ',end_mul]
      have hv := H.add_mem (stable _ ih) hx
      rw [map_sub,sub_add_cancel] at hv
      change D (((D+1)^n) x) + ((D+1)^n) x - x ∈ H
      rw [add_sub_assoc]
      exact H.add_mem hv ih
  have eq (n : ℕ) : q (((D+1)^n) x) = q x :=
    sub_eq_zero.mp (by rw [← map_sub]; exact (QuotientAddGroup.eq_zero_iff _).mpr (inc n))
  let ev : AddMonoid.End M →+ M := ⟨⟨fun B => B x,rfl⟩,fun _ _ => rfl⟩
  have h : q (ev (poly p a D)) = 0 := by rw [hd,map_zero,map_zero]
  rw [poly,map_sum,map_sum] at h
  have hm (i : ℕ) : q (ev (((D+1)^(p^a))^i)) = q x := by
    rw [← pow_mul];exact eq _
  simp only [hm,Finset.sum_const,Finset.card_range] at h
  exact (QuotientAddGroup.eq_zero_iff _).mp (show q (p • x) = 0 by rw [map_nsmul,h])

variable [Fact p.Prime]
theorem multiple {H : AddSubgroup M} {x : M} (outside : x ∉ H) (h : p • x ∈ H)
    (n : ℤ) (hn : n • x ∈ H) : (p : ℤ) ∣ n := by
  let q := QuotientAddGroup.mk' H
  have ne : q x ≠ 0 := fun e => outside ((QuotientAddGroup.eq_zero_iff _).mp e)
  have killed : p • q x = 0 := by
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr h
  rw [← addOrderOf_eq_prime killed ne,addOrderOf_dvd_iff_zsmul_eq_zero,← map_zsmul]
  exact (QuotientAddGroup.eq_zero_iff _).mpr hn

end MRScout.Lattice.Graph
#print axioms MRScout.Lattice.Graph.relation
#print axioms MRScout.Lattice.Graph.step
#print axioms MRScout.Lattice.Graph.multiple
