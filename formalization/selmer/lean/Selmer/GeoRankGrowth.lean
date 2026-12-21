import Selmer.GeoLattice
import Selmer.GeoPositive

/-!
# Growth of the point quotients from the Kummer presentation

After all torsion exponents the free summands are the only contributors
to growth. The calculation uses the geometric point-class map and its
kernel, and works for any decomposition produced by the integral model.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage
open KummerControl

variable {G A R T D : Type*} [Group G] [AddCommGroup A] [CommRing R]
  [AddCommGroup T] [Module R T] [AddCommGroup D] [Module R D]
  {π : R} {M : G →* AddMonoid.End A} {L : G →* Module.End R T}
  {N : G → Filter G} {J : G →* Module.End R D}
  {W : Tower π L N M} {E : Embedding J M} {P : W.Points E}

namespace Index

def multiply (r : R) : AddMonoid.End R where
  toFun x := r * x
  map_zero' := mul_zero _
  map_add' _ _ := mul_add _ _ _

theorem multiply_pow (r : R) (n : ℕ) (x : R) : (multiply r ^ n) x = r ^ n * x := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_mul]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change r * (multiply r ^ n) x = _
    rw [ih,mul_assoc]

abbrev truncated (π : R) (m : ℕ) := R ⧸ Ideal.span ({π ^ m} : Set R)

def reduce (π : R) (m : ℕ) : R →+ truncated π m := (Ideal.Quotient.mk _).toAddMonoidHom

theorem reduce_zero (π : R) (m : ℕ) (x : R) : reduce π m x = 0 ↔ π ^ m ∣ x :=
  Ideal.Quotient.eq_zero_iff_dvd _ _

theorem index_residue {k : Type*} [Field k] (ρ : R →+* k) (onto : Function.Surjective ρ)
    (ker : ∀ x, ρ x = 0 ↔ π ∣ x) : index (multiply π) = Nat.card k := by
  apply card_of_kernel (QuotientAddGroup.mk' (multiply π).range) ρ.toAddMonoidHom
    (QuotientAddGroup.mk'_surjective _) onto
  intro x
  rw [QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  change (∃ y, π * y = x) ↔ ρ x = 0
  rw [ker]
  exact exists_congr (fun _ => eq_comm)

theorem card_truncated (reg : Function.Injective (fun x : R => π • x)) (m : ℕ) :
    Nat.card (truncated π m) = index (multiply π) ^ m := by
  rw [← power (multiply π) reg]
  apply card_of_kernel (reduce π m) (QuotientAddGroup.mk' (multiply π ^ m).range)
    Ideal.Quotient.mk_surjective (QuotientAddGroup.mk'_surjective _)
  intro x
  rw [reduce_zero,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  change (∃ y, x = π ^ m * y) ↔ ∃ y, (multiply π ^ m) y = x
  exact exists_congr (fun y => by rw [multiply_pow,eq_comm])

end Index

namespace Tower.Points.Decomposition
open Index
variable (C : P.Decomposition)

abbrev torsionPart := ∀ i, Diagonal.cyclic π C.n i

def threshold := Finset.univ.sup (fun i => C.n i + 1)

theorem torsion_killed {m : ℕ} (hm : C.threshold ≤ m) (x : C.torsionPart) :
    π ^ m • x = 0 := by
  funext i
  obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective (x i)
  have le : C.n i + 1 ≤ m :=
    (Finset.le_sup (f := fun i => C.n i + 1) (Finset.mem_univ i)).trans hm
  rw [Pi.smul_apply,← hr]
  change Ideal.Quotient.mk _ (π ^ m * r) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
    (dvd_mul_of_dvd_left (pow_dvd_pow π le) _))

def truncate (m : ℕ) : P.subgroup →+ (C.U → truncated π m) × C.torsionPart where
  toFun x := (reduce π m ∘ (C.e x).1,(C.e x).2)
  map_zero' := by
    rw [map_zero]
    exact Prod.ext (funext fun _ => map_zero _) rfl
  map_add' x y := by
    rw [map_add]
    exact Prod.ext (funext fun _ => map_add _ _ _) rfl

theorem truncate_onto (m : ℕ) : Function.Surjective (C.truncate m) := by
  rintro ⟨x,y⟩
  choose u hu using fun i => Ideal.Quotient.mk_surjective (x i)
  refine ⟨C.e.symm (u,y),?_⟩
  change (reduce π m ∘ (C.e (C.e.symm (u,y))).1,(C.e (C.e.symm (u,y))).2) = _
  rw [C.e.apply_symm_apply]
  exact Prod.ext (funext hu) rfl

theorem truncate_zero {m : ℕ} (hm : C.threshold ≤ m) (x : P.subgroup) :
    C.truncate m x = 0 ↔ ∃ y, x = π ^ m • y := by
  constructor
  · intro hx
    have h (i : C.U) : π ^ m ∣ (C.e x).1 i :=
      (reduce_zero _ _ _).mp (congrFun (congrArg Prod.fst hx) i)
    choose y hy using h
    refine ⟨C.e.symm (y,0),C.e.injective ?_⟩
    rw [map_smul,C.e.apply_symm_apply,Prod.smul_mk,smul_zero]
    have hs := congrArg Prod.snd hx
    exact Prod.ext (funext hy) hs
  · rintro ⟨y,rfl⟩
    change (reduce π m ∘ (C.e (π ^ m • y)).1,(C.e (π ^ m • y)).2) = _
    rw [map_smul]
    exact Prod.ext (funext fun i => (reduce_zero _ _ _).mpr ⟨(C.e y).1 i,rfl⟩)
      (C.torsion_killed hm (C.e y).2)

theorem quotient_size {m : ℕ} (hm : C.threshold ≤ m) :
    Nat.card (W.quotient m) =
      index (multiply π) ^ (m * Fintype.card C.U) * Nat.card C.torsionPart := by
  have h := card_of_kernel (P.pointClass m) (C.truncate m) (P.pointClass_surjective m)
    (C.truncate_onto m) (fun x => (P.pointClass_kernel m x).trans (C.truncate_zero hm x).symm)
  rw [h,Nat.card_prod,Nat.card_fun,card_truncated C.regular,Nat.card_eq_fintype_card,pow_mul]

theorem quotient_growth {m : ℕ} (hm : C.threshold ≤ m) (s : ℕ) :
    Nat.card (W.quotient (m+s)) =
      Nat.card (W.quotient m) * index (multiply π) ^ (s * Fintype.card C.U) := by
  rw [C.quotient_size (hm.trans (Nat.le_add_right m s)),C.quotient_size hm,
    add_mul,pow_add,mul_right_comm]

end Tower.Points.Decomposition
end Selmer.KummerPreimage

#print axioms Selmer.KummerPreimage.Index.index_residue
#print axioms Selmer.KummerPreimage.Index.card_truncated
#print axioms Selmer.KummerPreimage.Tower.Points.Decomposition.quotient_size
#print axioms Selmer.KummerPreimage.Tower.Points.Decomposition.quotient_growth
