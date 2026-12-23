import MRField.Release.QAInterpDiv

/-! Shifted coefficients on every face, and a single punctured interpolant.
Only the proper vertices need point data. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace QAInterp
open MRChecks.Power MRChecks.Raw MRChecks.Interpolation Finset
open MRField MRField.Orbit SAV
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {m p t l M d n : ℕ} [hp : Fact p.Prime]
    (F : Grid k p m t l M) (u v : Fin l → Fin M) (sign : Indices p t →* Indices p t)
    {T : Type} [AddCommGroup T] [Module (Coeff.O p t) T]
    (ρ : GK k →* Module.End (Coeff.O p t) T)

def shifted (x : Finset (Fin l) → GK k → T) (c : T) (S : Finset (Fin l)) (g : GK k) :=
  Coeff.pi p t • x S g - base F u v sign ρ S g c + c

theorem base_mul (S : Finset (Fin l)) (g h : GK k) (c : T) :
    base F u v sign ρ S (g*h) c =
      base F u v sign ρ S g (base F u v sign ρ S h c) := by
  simp only [base,weight,map_mul,LinearMap.smul_apply,Module.End.mul_apply,map_smul,mul_smul]
  exact smul_comm _ _ _

theorem shifted_cross (x : Finset (Fin l) → GK k → T) (c : T) (S : Finset (Fin l))
    (h : Cross F u v sign ρ S (x S)) :
    Cross F u v sign ρ S (shifted F u v sign ρ x c S) := by
  intro g r
  simp only [shifted,h g r,smul_add,base_mul,map_add,map_sub,map_smul]
  abel

theorem diff_base (c : T) (B U : Finset (Fin l)) (dis : Disjoint B U) (g : GK k) :
    diff (fun S => base F u v sign ρ S g c) B U =
      (Coeff.pi p t)^#U • ((∏ i ∈ U, slope F u v sign g i) • base F u v sign ρ B g c) := by
  induction U using Finset.induction_on generalizing B with
  | empty => simp [empty_diff]
  | @insert i U hi ih =>
    obtain ⟨hb,hd⟩ := disjoint_insert_right.mp dis
    have e : base F u v sign ρ (insert i B) g c =
        (1 + Coeff.pi p t * slope F u v sign g i) • base F u v sign ρ B g c := by
      simp only [base,LinearMap.smul_apply,weight,edge F u v sign B i hb,map_mul,
        mul_smul,slope,digit_eq]
    rw [step _ _ _ _ hi,ih _ (disjoint_insert_left.mpr ⟨hi,hd⟩),ih _ hd,
      e,add_smul,one_smul,smul_add,smul_add,add_sub_cancel_left,
      card_insert_of_notMem hi,prod_insert hi,pow_succ (Coeff.pi p t)]
    simp only [mul_smul]
    rw [smul_comm (∏ j ∈ U, slope F u v sign g j) (Coeff.pi p t),
      smul_comm (∏ j ∈ U, slope F u v sign g j) (slope F u v sign g i)]

theorem shift_integral (x : Finset (Fin l) → GK k → T) (c : T)
    (B U : Finset (Fin l)) (dis : Disjoint B U)
    (h : diff (fun S => Coeff.pi p t • x S) B U ∈ multiples (Coeff.pi p t) (#U) (GK k → T)) :
    diff (shifted F u v sign ρ x c) B U ∈ multiples (Coeff.pi p t) (#U) (GK k → T) := by
  apply (pi_mem _).mpr
  intro g
  have e : diff (shifted F u v sign ρ x c) B U g =
      diff (fun S => Coeff.pi p t • x S) B U g -
      diff (fun S => base F u v sign ρ S g c) B U +
      diff (fun _ => c) B U := by
    simp only [diff,Finset.sum_apply,Pi.smul_apply,shifted,smul_add,smul_sub,
      sum_add_distrib,sum_sub_distrib]
  rw [e,diff_base F u v sign ρ c B U dis g]
  apply Submodule.add_mem
  · exact Submodule.sub_mem _ ((pi_mem _).mp h g) ⟨_,rfl⟩
  obtain h0 | ⟨i,hi⟩ := U.eq_empty_or_nonempty
  · subst U
    exact ⟨c,by simp [empty_diff]⟩
  have z : diff (fun _ => c) B U = 0 := by
    rw [← insert_erase hi,step _ _ _ _ (notMem_erase _ _)]
    exact sub_self _
  rw [z]
  exact Submodule.zero_mem _

variable (L : Submodule (Coeff.O p t) (GK k → T)) (I : Set (GK k))
    (τ : Fin l → Fin M → GK k) (list : Fin d → GK k)
    (D : Finset (Fin l)) (x : Finset (Fin l) → GK k → T)

/-- The data at an individual good vertex, independent of all other vertices. -/
def Good (S : Finset (Fin l)) :=
  Cross F u v sign ρ S (x S) ∧ x S ∈ L ∧
    (∀ g ∈ away I τ, x S g = 0) ∧
    (∀ i j, vertex u v S i ≠ j → x S (τ i j) = 0)

theorem face_poly (reg : regular (Coeff.pi p t) T)
    (detect : Detects (Coeff.pi p t) ρ L I list)
    (prec : #D ≤ n) (hc : Mono (Coeff.pi p t) τ list u v D x n)
    (good : ∀ S ⊆ D, Good F u v sign ρ L I τ x S) (c : T)
    (B U : Finset (Fin l)) (sub : B ∪ U ⊆ D) (dis : Disjoint B U) :
    ∃ Y : Finset (Fin l) → GK k → T, ∀ H ⊆ U,
      diff (shifted F u v sign ρ x c) B H = Coeff.pi p t ^ #H • Y H ∧
      eval (Coeff.pi p t) Y H = shifted F u v sign ρ x c (B ∪ H) := by
  have checks := tests F u v sign ρ L I τ list D x reg detect prec hc
    (fun S hs => (good S hs).2.2.2) (fun S hs => (good S hs).1)
    (fun S hs => (good S hs).2.1) (fun S hs => (good S hs).2.2.1)
  obtain ⟨Z,hz⟩ := MRChecks.Integrality.exists_polynomial _ _ _ _ _ _ _ _ _ checks U B sub dis
  have h (H : Finset (Fin l)) : ∃ y : GK k → T, H ⊆ U →
      diff (shifted F u v sign ρ x c) B H = Coeff.pi p t ^ #H • y := by
    by_cases hh : H ⊆ U
    · obtain ⟨y,hy⟩ := shift_integral F u v sign ρ x c B H (dis.mono_right hh)
        ⟨Z H,(hz H hh).1⟩
      exact ⟨y,fun _ => hy⟩
    exact ⟨0,fun he => (hh he).elim⟩
  choose Y hy using h
  refine ⟨Y,fun H hh => ⟨hy H hh,?_⟩⟩
  rw [← reconstruct (shifted F u v sign ρ x c) _ _ (dis.mono_right hh)]
  exact sum_congr rfl fun A ha => (hy A ((mem_powerset.mp ha).trans hh)).symm

/-- The top coefficient is set to zero. Every supplied vertex, including
all proper faces at once, is recovered by this one polynomial. -/
theorem puncture (reg : regular (Coeff.pi p t) T)
    (detect : Detects (Coeff.pi p t) ρ L I list)
    (prec : #D ≤ n) (hc : ∀ H ⊂ D, Mono (Coeff.pi p t) τ list u v H x n)
    (good : ∀ S ⊂ D, Good F u v sign ρ L I τ x S) (c : T) :
    ∃ Y : Finset (Fin l) → GK k → T, Y D = 0 ∧ ∀ H ⊂ D,
      diff (shifted F u v sign ρ x c) ∅ H = Coeff.pi p t ^ #H • Y H ∧
      eval (Coeff.pi p t) Y H = shifted F u v sign ρ x c H := by
  have h (H : Finset (Fin l)) : ∃ y : GK k → T,
      (H = D → y = 0) ∧ (H ⊂ D →
        diff (shifted F u v sign ρ x c) ∅ H = Coeff.pi p t ^ #H • y) := by
    by_cases hh : H ⊂ D
    · obtain ⟨le,ne⟩ := Finset.ssubset_iff_subset_ne.mp hh
      obtain ⟨Y,hy⟩ := face_poly F u v sign ρ L I τ list H x reg detect
        ((card_le_card le).trans prec) (hc H hh)
        (fun S hs => good S (Finset.ssubset_of_subset_of_ssubset hs hh))
        c ∅ H (by simp) (by simp)
      exact ⟨Y H,fun he => (ne he).elim,fun _ => (hy H (Finset.Subset.refl _)).1⟩
    exact ⟨0,fun _ => rfl,fun he => (hh he).elim⟩
  choose Y top hy using h
  refine ⟨Y,top D rfl,fun H hh => ⟨hy H hh,?_⟩⟩
  have e := reconstruct (shifted F u v sign ρ x c) ∅ H (by simp)
  rw [empty_union] at e
  rw [← e]
  exact sum_congr rfl fun A ha => (hy A
    (Finset.ssubset_of_subset_of_ssubset (mem_powerset.mp ha) hh)).symm

/-- The raw, missing and proper fields in the order used by Expansion.Box.
The differential vanishes exactly, so any target precision is available. -/
theorem corner (z : Fin l) (J : Finset (Fin l)) (out : z ∉ J)
    (reg : regular (Coeff.pi p t) T)
    (detect : Detects (Coeff.pi p t) ρ L I list)
    (prec : #(insert z J) ≤ n)
    (hc : ∀ H ⊂ insert z J, Mono (Coeff.pi p t) τ list u v H x n)
    (good : ∀ S ⊂ insert z J, Good F u v sign ρ L I τ x S) (c : T) :
    ∃ raw : GK k → Finset (Fin l) → T,
      (∀ g, raw g (insert z J) = 0) ∧
      (∀ g, ∀ H ⊂ insert z J, eval (Coeff.pi p t) (raw g) H =
        shifted F u v sign ρ x c H g) ∧
      ∀ g h, ∀ H ⊂ insert z J,
        MRChecks.Action.factor (Coeff.pi p t) (slope F u v sign g) H (z::J.toList) •
          base F u v sign ρ ∅ g (eval (Coeff.pi p t) (raw h) H) -
          eval (Coeff.pi p t) (raw (g*h)) H + eval (Coeff.pi p t) (raw g) H ∈
          multiples (Coeff.pi p t) (#J+2) T := by
  obtain ⟨Y,top,hy⟩ := puncture F u v sign ρ L I τ list (insert z J) x reg detect prec hc good c
  let raw := fun (g : GK k) H => Y H g
  have read (g) (H) (hh : H ⊂ insert z J) :
      eval (Coeff.pi p t) (raw g) H = shifted F u v sign ρ x c H g := by
    simpa only [eval,Finset.sum_apply,Pi.smul_apply,raw] using congrFun (hy H hh).2 g
  refine ⟨raw,fun g => congrFun top g,read,?_⟩
  intro g h H hh
  have nd : (z::J.toList).Nodup := List.nodup_cons.mpr ⟨by simpa using out,J.nodup_toList⟩
  have sub : H ⊆ (z::J.toList).toFinset := by simpa using (Finset.ssubset_iff_subset_ne.mp hh).1
  have eq := action F u v sign ∅ H (by simp) _ nd sub g
  rw [empty_union] at eq
  rw [read _ _ hh,read _ _ hh,read _ _ hh,shifted_cross F u v sign ρ x c H (good H hh).1 g h]
  simp only [base,LinearMap.smul_apply,← mul_smul,eq]
  convert Submodule.zero_mem (multiples (Coeff.pi p t) (#J+2) T) using 1
  abel

end QAInterp
#print axioms QAInterp.shifted_cross
#print axioms QAInterp.diff_base
#print axioms QAInterp.face_poly
#print axioms QAInterp.puncture
#print axioms QAInterp.corner
