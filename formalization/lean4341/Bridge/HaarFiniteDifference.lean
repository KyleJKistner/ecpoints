import Bridge.HaarFiniteArrays
import Selmer.Difference

/-!
# From the archived mixed-coefficient identity to finite character arrays

The recursively defined row difference is the alternating sum in
Selmer.Difference. Applying its bitdiff_full gives the character identity
after passing to any additive matrix group on which the next layer is
invisible to the character.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

namespace ECPoints.Conductor.HaarFinite

open Selmer.Difference
open scoped Classical

variable {T : Type*} [AddCommGroup T] {R : Type*} [CommRing R] {D : Type*}
    {j l : ℕ}

/-- Match our positive first copy to false in the archive. -/
def copies (z : Fin j → (Fin l → Bool) × (Fin l → Bool)) : Bits (Fin j) (Fin l) :=
  fun i b => if b then (z i).2 else (z i).1

def selectRows (z : Fin j → (Fin l → Bool) × (Fin l → Bool)) (η : Fin j → Bool) :
    BitRows j l :=
  fun i => copies z i (η i)

private theorem selectRows_cons (z : Fin j → (Fin l → Bool) × (Fin l → Bool))
    (r : (Fin l → Bool) × (Fin l → Bool)) (b : Bool) (η : Fin j → Bool) :
    selectRows (Fin.cons r z) (Fin.cons b η) =
      Fin.cons (if b then r.2 else r.1) (selectRows z η) := by
  funext i
  cases i using Fin.cases <;> simp [selectRows, copies]

private theorem sign_cons (R : Type*) [CommRing R] (b : Bool) (η : Fin j → Bool) :
    sign R (Fin.cons b η) = (if b then (-1 : R) else 1) * sign R η := by
  unfold sign
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- The two conventions for row differences coincide after any additive
map to matrices. This includes j = 0. -/
theorem map_rowDiff (ι : T →+ Matrix D D R) (f : BitRows j l → T)
    (z : Fin j → (Fin l → Bool) × (Fin l → Bool)) :
    ι (rowDiff j f z) = ∑ η, sign R η • ι (f (selectRows z η)) := by
  induction j with
  | zero =>
    rw [rowDiff, Fintype.sum_unique]
    simp [sign]
    congr 2
    exact Subsingleton.elim _ _
  | succ j ih =>
    rw [← Fin.cons_self_tail z, rowDiff_cons, ih]
    rw [← (Fin.consEquiv (n := j) (fun _ => Bool)).sum_comp
      (fun η => sign R η • ι (f (selectRows (Fin.cons (z 0) (Fin.tail z)) η))),
      Fintype.sum_prod_type, Fintype.sum_bool]
    have hc (b : Bool) (η : Fin j → Bool) :
        Fin.consEquiv (n := j) (fun _ => Bool) (b, η) = Fin.cons b η := rfl
    simp only [hc, sign_cons, selectRows_cons, Bool.false_eq_true, ↓reduceIte,
      neg_one_mul, one_mul, neg_smul, map_sub, smul_sub, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    rw [sub_eq_add_neg, add_comm]

theorem cast_bitProduct (R : Type*) [CommRing R]
    (z : Fin j → (Fin l → Bool) × (Fin l → Bool)) (h : Fin l) :
    (bitProduct (columns j l z h) : R) = ∏ i, gap R (copies z) i h := by
  rw [bitProduct, Int.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [columns, Equiv.coe_fn_mk, copies, gap, bit, Bool.false_eq_true, ↓reduceIte]
  cases (z i).1 h <;> cases (z i).2 h <;> simp

theorem map_column_sum (ι : T →+ Matrix D D R) (π : R) (v : T) (B : Matrix D D R)
    (hv : ι v = π ^ j • B) (z : Fin j → (Fin l → Bool) × (Fin l → Bool)) :
    ι (∑ h, bitProduct (columns j l z h) • v) =
      π ^ j • ∑ h, (∏ i, gap R (copies z) i h) • B := by
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_zsmul, hv, ← Int.cast_smul_eq_zsmul R, cast_bitProduct, smul_comm]

/-- The filtration is read entrywise in the finite coefficient ring. -/
def InLayer (π : R) (ι : T →+ Matrix D D R) (j : ℕ) (v : T) : Prop :=
  ∀ r s, π ^ j ∣ ι v r s

theorem InLayer.factor {π : R} {ι : T →+ Matrix D D R} {v : T}
    (h : InLayer π ι j v) : ∃ B : Matrix D D R, ι v = π ^ j • B := by
  choose b hb using h
  exact ⟨Matrix.of b, Matrix.ext fun r s => hb r s⟩

variable {A O : Type*} [Fintype A] [Fintype O]

/-- Group-basis evaluation after fixing the outside bits d. -/
def evaluated (π : R) (C : A → Matrix D D R) (n : A → Fin j → Fin l → ℕ)
    (outside : A → O → ℕ) (d : O → Bool) (x : BitRows j l) : Matrix D D R :=
  ∑ a, ((∏ q, ((1 + π) ^ (d q).toNat) ^ outside a q) *
    ∏ i, row π (n a i) (x i)) • C a

/-- The congruence in the original finite additive group, with no
assumption on a probability law or a character. -/
theorem inLayer_of_mixed (ι : T →+ Matrix D D R) (π : R) (v : T) (B : Matrix D D R)
    (hv : ι v = π ^ j • B) (C : A → Matrix D D R) (n : A → Fin j → Fin l → ℕ)
    (outside : A → O → ℕ) (d : O → Bool) (hm : Mixed π C n B)
    (f : BitRows j l → T) (he : ∀ x, ι (f x) = evaluated π C n outside d x)
    (z : Fin j → (Fin l → Bool) × (Fin l → Bool)) :
    InLayer π ι (j + 1) (rowDiff j f z - ∑ h, bitProduct (columns j l z h) • v) := by
  intro r s
  rw [map_sub, map_rowDiff, map_column_sum ι π v B hv]
  simp_rw [he]
  simpa only [Fintype.card_fin, evaluated, matrixZ, term, selectRows] using
    bitdiff_full π C n (copies z) B outside d hm r s

/-- The next layer is killed by the character, giving precisely the identity
used in independent-column factorization. -/
theorem columnIdentity_of_mixed (ι : T →+ Matrix D D R) (π : R) (v : T) (B : Matrix D D R)
    (hv : ι v = π ^ j • B) (C : A → Matrix D D R) (n : A → Fin j → Fin l → ℕ)
    (outside : A → O → ℕ) (d : O → Bool) (hm : Mixed π C n B)
    (f : BitRows j l → T) (he : ∀ x, ι (f x) = evaluated π C n outside d x)
    (ψ : AddChar T ℂ) (hk : ∀ x, InLayer π ι (j + 1) x → ψ x = 1) :
    ColumnIdentity j l ψ v f := by
  intro z
  have h := hk _ (inLayer_of_mixed ι π v B hv C n outside d hm f he z)
  rw [← sub_add_cancel (rowDiff j f z) (∑ h, bitProduct (columns j l z h) • v),
    AddChar.map_add_eq_mul, h, one_mul]

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.map_rowDiff
#print axioms ECPoints.Conductor.HaarFinite.inLayer_of_mixed
#print axioms ECPoints.Conductor.HaarFinite.columnIdentity_of_mixed
