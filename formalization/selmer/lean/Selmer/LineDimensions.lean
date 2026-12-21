import Selmer.LineDuality

/-!
# The deterministic identity and the doubled surviving correction

All rank formulas use ordinary local and global dimensions. In
particular the hypotheses do not contain the Greenberg–Wiles formula
for the two Selmer groups or the dimension of their connecting image.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Line
open Module Filter Primitive
open scoped Classical

variable {k L V R U B T Γ S : Type*} [Field k]
  [AddCommGroup L] [Module k L] [AddCommGroup V] [Module k V]
  [AddCommGroup R] [Module k R] [AddCommGroup U] [Module k U]
  [AddCommGroup B] [Module k B] [AddCommGroup T] [Module k T]

theorem map_dimension [FiniteDimensional k L] (i : L →ₗ[k] V) (W : Submodule k L)
    (h : LinearMap.ker i ≤ W) :
    finrank k (W.map i) + finrank k (LinearMap.ker i) = finrank k W := by
  have e := (i.domRestrict W).finrank_range_add_finrank_ker
  rwa [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at e

theorem comap_dimension [FiniteDimensional k L] [FiniteDimensional k V]
    (i : L →ₗ[k] V) (W : Submodule k V) :
    finrank k (W.comap i) + finrank k (LinearMap.range i ⊔ W : Submodule k V) =
      finrank k L + finrank k W := by
  have h := map_dimension i (W.comap i) (LinearMap.ker_le_comap i)
  rw [Submodule.map_comap_eq] at h
  have r := i.finrank_range_add_finrank_ker
  have s := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range i) W
  omega

variable {i : L →ₗ[k] V} {j : V →ₗ[k] R} (D : Diagram i j U B T)
  [Group Γ] {A : Plane Γ k} {N : Γ → Filter Γ} {X : Classes A R}
  (Y : Global X N i j)

def h0 (χ : Γ →* k) : ℕ := if ∀ g, χ g = 1 then 1 else 0

namespace Diagram

theorem pullback (t : L) : t ∈ D.SL ↔ i t ∈ D.SV := by
  change D.a (D.l t) ∈ D.W ↔ D.v (i t) ∈ D.W
  rw [D.left]

include Y in
theorem image_eq : D.SL.map i = LinearMap.ker j ⊓ D.SV := by
  ext y
  rw [Submodule.mem_map,Submodule.mem_inf,LinearMap.mem_ker,Y.exact]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,rfl⟩,(D.pullback t).mp ht⟩
  · rintro ⟨⟨t,rfl⟩,hy⟩
    exact ⟨t,(D.pullback t).mpr hy,rfl⟩

variable [FiniteDimensional k U] [FiniteDimensional k T]
  [FiniteDimensional k L] [FiniteDimensional k V] [FiniteDimensional k R]

omit [FiniteDimensional k V] in
theorem gw (pt : D.PT) :
    finrank k D.SL + finrank k U + finrank k (LinearMap.ker D.m) =
    finrank k D.SM + finrank k L + finrank k D.IL := by
  have a := D.ann_rank (D.SM.map D.m)
  rw [D.annihilator pt] at a
  have b := comap_dimension D.l D.IL
  have c := map_dimension D.m D.SM (LinearMap.ker_le_comap D.m)
  unfold SL
  omega

include Y in
omit [FiniteDimensional k U] [FiniteDimensional k T] [FiniteDimensional k R] in
theorem plane_rank (ns : A.Nonsplit) :
    finrank k D.SV + h0 A.m = finrank k D.SL + finrank k (D.SV.map j) := by
  have inc : LinearMap.ker i ≤ D.SL := by
    intro t ht
    rw [D.pullback,LinearMap.mem_ker.mp ht]
    exact D.SV.zero_mem
  have a := map_dimension i D.SL inc
  rw [D.image_eq Y,Y.kernel_dimension ns] at a
  have b := (j.domRestrict D.SV).finrank_range_add_finrank_ker
  have e : finrank k (LinearMap.ker (j.domRestrict D.SV)) =
      finrank k (LinearMap.ker j ⊓ D.SV : Submodule k V) := by
    let w := LinearMap.ker j ⊓ D.SV
    have eq : LinearMap.ker (j.domRestrict D.SV) = w.comap D.SV.subtype := by
      ext y
      exact ⟨fun h => ⟨h,y.property⟩,fun h => h.1⟩
    rw [eq]
    exact (Submodule.comapSubtypeEquivOfLe (show w ≤ D.SV from inf_le_right)).finrank_eq
  rw [LinearMap.range_domRestrict,e] at b
  unfold h0
  omega

/-- The raw Euler number h is the sum of the local invariant dimensions.
The signed excess at the fixed places is bad. The remaining arithmetic
conversion subtracts global invariants from the residual generator count. -/
structure Euler (A : Plane Γ k) (n d : ℕ) (bad : ℤ) : Prop where
  ordinary : ∃ h : ℕ,
    finrank k L + h0 A.m + h = finrank k U + h0 A.l + finrank k (LinearMap.ker D.m) ∧
    (finrank k D.IL : ℤ) = h + (n : ℤ) + bad
  descent : d + h0 A.l = finrank k D.SV

include Y in
theorem identity (ns : A.Nonsplit) (pt : D.PT) {n d : ℕ} {bad : ℤ} (E : D.Euler A n d bad) :
    (d : ℤ) = n + (bad - 2 * h0 A.m) + finrank k D.SM + finrank k (D.SV.map j) := by
  obtain ⟨⟨h,e,f⟩,g⟩ := E
  have a := D.gw pt
  have b := D.plane_rank Y ns
  omega

include Y in
theorem lower (ns : A.Nonsplit) (pt : D.PT) {n d : ℕ} {bad : ℤ} (E : D.Euler A n d bad) :
    (n : ℤ) + (bad - 2 * h0 A.m) ≤ d := by
  rw [D.identity Y ns pt E]
  omega

variable (P : Places S Γ N)

include Y in
omit [FiniteDimensional k L] [FiniteDimensional k V] [FiniteDimensional k R] in
theorem onto_small (pt : D.PT) (odd : (2 : k) ≠ 0)
    (inj : (∀ g, A.m g = 1) → InjectiveH₂ P A.l)
    (localLift : ∀ r ∈ D.SM, Liftable A P (X.rep r)) (small : D.SM ≤ X.line) :
    D.SV.map j = D.SM := by
  apply le_antisymm D.project
  intro r hr
  by_cases z : r = 0
  · rw [z]
    exact Submodule.zero_mem _
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (small hr)
  have nz : X.z ≠ 0 := by intro h; rw [h,smul_zero] at ht; exact z ht.symm
  have nt : t ≠ 0 := by intro h; rw [h,zero_smul] at ht; exact z ht.symm
  have tr := X.trivial nz
  obtain ⟨y,hy⟩ := Y.lift P (inj tr) tr r (localLift r hr)
  have spans (s : R) (hs : s ∈ D.SM) : ∃ u : k, s = u • j y := by
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (small hs)
    exact ⟨a/t,by rw [hy,← ht,smul_smul,div_mul_cancel₀ _ nt,ha]⟩
  rw [← hy]
  exact D.correct pt odd y spans (by rwa [hy]) (fun t => (Y.exact _).mpr ⟨t,rfl⟩)

omit [FiniteDimensional k L] [FiniteDimensional k V] [FiniteDimensional k U]
    [FiniteDimensional k T] [FiniteDimensional k R] in
theorem small_dim (small : D.SM ≤ X.line) :
    finrank k D.SM = if X.z ≠ 0 ∧ X.z ∈ D.SM then 1 else 0 := by
  split
  · rename_i yes
    have e : D.SM = X.line :=
      le_antisymm small ((Submodule.span_singleton_le_iff_mem _ _).mpr yes.2)
    rw [e,Classes.line,finrank_span_singleton yes.1]
  · rename_i no
    suffices D.SM = ⊥ by rw [this,finrank_bot]
    apply (Submodule.eq_bot_iff _).mpr
    intro r hr
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (small hr)
    by_cases z : X.z = 0
    · rw [z,smul_zero] at ha
      exact ha.symm
    by_cases e : a = 0
    · rw [e,zero_smul] at ha
      exact ha.symm
    exact False.elim (no ⟨z,by
      have h := D.SM.smul_mem a⁻¹ hr
      rwa [← ha,inv_smul_smul₀ e] at h⟩)

include Y in
theorem corrected (ns : A.Nonsplit) (pt : D.PT) (odd : (2 : k) ≠ 0)
    (inj : (∀ g, A.m g = 1) → InjectiveH₂ P A.l)
    (localLift : ∀ r ∈ D.SM, Liftable A P (X.rep r)) (small : D.SM ≤ X.line)
    {n d : ℕ} {bad : ℤ} (E : D.Euler A n d bad) :
    (d : ℤ) = n + (bad - 2 * h0 A.m) + 2 * (if X.z ≠ 0 ∧ X.z ∈ D.SM then 1 else 0) := by
  rw [D.identity Y ns pt E,D.onto_small Y P pt odd inj localLift small,D.small_dim small]
  split <;> push_cast <;> ring

end Diagram
end Selmer.Line

#print axioms Selmer.Line.Diagram.image_eq
#print axioms Selmer.Line.Diagram.gw
#print axioms Selmer.Line.Diagram.plane_rank
#print axioms Selmer.Line.Diagram.identity
#print axioms Selmer.Line.Diagram.lower
#print axioms Selmer.Line.Diagram.onto_small
#print axioms Selmer.Line.Diagram.corrected
