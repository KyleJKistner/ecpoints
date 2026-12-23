import MRChecks.Power

/-!
# Integral interpolation of Selmer representatives on a colored box

Apply with M a module of continuous one-cochains, N a lattice of values of
their differentials, V a product of lattices of inertia and test evaluations,
and E the set of pairs of group elements. L imposes the rational finite
conditions on the local cochain module U at the common support. No
simultaneous global lift of the exact local conditions is required.
A at base B includes the character there. Both the cocycle equations
and local conditions can be supplied at finite precision.
-/

noncomputable section
set_option autoImplicit false
namespace MRChecks.Integrality

open Finset MRChecks.Action MRChecks.Raw MRChecks.Power MRChecks.Interpolation

variable {ι R M N V E U : Type} [DecidableEq ι] [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup V] [Module R V]
    [AddCommGroup U] [Module R U]
    (π : R) (D : Finset ι) (X : Finset ι → M) (res : M →ₗ[R] U) (L : Submodule R U)
    (test : M →ₗ[R] V) (a : E → ι → R)
    (A : Finset ι → E → M →ₗ[R] N) (C : E → M →ₗ[R] N)

/-- Conditions to be checked only on vertices and two-dimensional faces,
plus the common residual detection assertion. -/
structure Tests : Prop where
  regularN : Power.regular π N
  regularV : Power.regular π V
  saturated : ∀ (m : ℕ) (x : U), π^m • x ∈ L → x ∈ L
  local_ok : ∀ S ⊆ D, res (X S) ∈ L ⊔ multiples π (#D) U
  scaled : ∀ S ⊆ D, X S ∈ multiples π 1 M
  colors : ∀ B T : Finset ι, B ∪ T ⊆ D → Disjoint B T → #T = 2 →
    test (diff X B T) ∈ multiples π (#D) V
  equation : ∀ B T : Finset ι, B ∪ T ⊆ D → Disjoint B T → ∀ e,
    factor π (a e) T D.toList • A B e (X (B ∪ T)) + C e (X (B ∪ T)) ∈ multiples π (#D) N
  detector : ∀ B S : Finset ι, B ∪ S ⊆ D → Disjoint B S → ∀ x, res x ∈ L ⊔ multiples π 1 U →
    test x ∈ multiples π 1 V →
    (∀ e, factor π (a e) S D.toList • A B e x + C e x ∈ multiples π 1 N) →
    x ∈ multiples π 1 M

theorem integral (h : Tests π D X res L test a A C) (S B : Finset ι)
    (sub : B ∪ S ⊆ D) (dis : Disjoint B S) :
    diff X B S ∈ multiples π (#S) M := by
  induction S using Finset.strongInductionOn generalizing B with
  | _ S ih =>
    obtain h0 | ⟨i,hit⟩ := S.eq_empty_or_nonempty
    · subst S
      exact ⟨diff X B ∅,by simp⟩
    obtain ⟨T,hi,eqT⟩ : ∃ T, i ∉ T ∧ S = insert i T :=
      ⟨S.erase i, notMem_erase _ _,(insert_erase hit).symm⟩
    subst S
    have d := Finset.disjoint_insert_right.mp dis
    have step (U : Finset ι) (hU : U ⊂ insert i T) :
        diff X B U ∈ multiples π (#U) M := by
      have inc := (Finset.ssubset_iff_subset_ne.mp hU).1
      exact ih U hU B ((Finset.union_subset_union (Finset.Subset.refl B) inc).trans sub)
        (dis.mono_right inc)
    by_cases ht : #T = 0
    · rw [card_insert_of_notMem hi,ht]
      exact preserves _ _ _ _ fun U hU => h.scaled _
        ((Finset.union_subset_union (Finset.Subset.refl B) hU).trans sub)
    have opp : insert i B ∪ T ⊆ D := by rw [insert_union,← union_insert]; exact sub
    have ht' := Finset.ssubset_insert hi
    have close : diff X B (insert i T) ∈ multiples π (#T) M := by
      rw [Raw.step _ _ _ i hi]
      exact (multiples π (#T) M).sub_mem
        (ih T ht' (insert i B) opp (Finset.disjoint_insert_left.mpr ⟨hi,d.2⟩))
        (step T ht')
    obtain ⟨x,hx⟩ := close
    have nt : #(insert i T) = #T + 1 := card_insert_of_notMem hi
    have level : #T+1 ≤ #D := by
      rw [← nt]
      exact card_le_card ((Finset.subset_union_right (s₁ := B)).trans sub)
    have loc : res x ∈ L ⊔ multiples π 1 U := by
      apply near π L h.saturated (n:=#T)
      rw [← map_smul,← hx]
      apply (sup_le_sup_left (weaken (M:=U) π level) L)
      change diff X B (insert i T) ∈ Submodule.comap res (L ⊔ multiples π (#D) U)
      exact preserves _ _ _ _ fun Z hZ => h.local_ok _
        ((Finset.union_subset_union (Finset.Subset.refl B) hZ).trans sub)
    have van : test x ∈ multiples π 1 V := by
      have big := Raw.detected X B (insert i T) D test _ h.colors sub dis (by omega)
      have z := weaken π level big
      rw [hx,map_smul] at z
      exact final_digit π h.regularV z
    have coc (e : E) :
        factor π (a e) (insert i T) D.toList • A B e x + C e x ∈ multiples π 1 N := by
      have eq (Z : Finset ι) (u : Z ⊆ insert i T) :=
        weaken π (show #(insert i T) ≤ #D by omega) (h.equation B Z
          ((Finset.union_subset_union (Finset.Subset.refl B) u).trans sub)
          (dis.mono_right u) e)
      have v := finite_defect π X B _ dis (a e) D.toList (A B e) (C e) step eq
      rw [nt,hx,map_smul,map_smul,smul_comm _ (π^#T),← smul_add] at v
      exact final_digit π h.regularN v
    obtain ⟨y,hy⟩ := h.detector B _ sub dis x loc van coc
    exact ⟨y,by rw [nt,pow_succ,mul_smul,hx,hy,pow_one]⟩

/-- A single coefficient vector interpolates all vertices of every face. -/
theorem exists_polynomial (h : Tests π D X res L test a A C) (S B : Finset ι)
    (sub : B ∪ S ⊆ D) (dis : Disjoint B S) :
    ∃ Y : Finset ι → M, ∀ U ⊆ S,
      diff X B U = π ^ #U • Y U ∧ eval π Y U = X (B ∪ U) := by
  classical
  have make (U : Finset ι) : ∃ y, U ⊆ S → diff X B U = π ^ #U • y := by
    by_cases hu : U ⊆ S
    · obtain ⟨y,hy⟩ := integral π D X res L test a A C h U B
        ((Finset.union_subset_union (Finset.Subset.refl B) hu).trans sub) (dis.mono_right hu)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0,fun hf => False.elim (hu hf)⟩
  choose Y hy using make
  refine ⟨Y,fun U hu => ⟨hy U hu,?_⟩⟩
  rw [← reconstruct X _ _ (dis.mono_right hu)]
  exact sum_congr rfl fun H hH => (hy H ((mem_powerset.mp hH).trans hu)).symm

end MRChecks.Integrality
#print axioms MRChecks.Integrality.exists_polynomial
