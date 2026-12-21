import Bridge.Saturation
import Bridge.Density

/-!
# A rank-to-points test without a residual hypothesis

Work over ℚ with finite Galois extensions of exponent dividing d.
A finite list accounts first for new torsion and then for division
points modulo E(ℚ). Neither degree nor commutativity is required.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000
namespace ECPoints.Curve
open SAV Stability Displacement Reduction Division
open OAI.NumberTheory.RankCircuits.XL North Reef

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] {d : ℕ}

omit [E.IsElliptic] in
theorem field_degree (P : Reduction.geometric E) :
    FiniteDimensional ℚ (Reduction.field P) := by
  unfold Reduction.field
  exact IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)

abbrev embed (E : WeierstrassCurve ℚ) := Pt.act (A := E) (Rat.castHom QB)

omit [E.IsElliptic] in
theorem into_rational (F : Fields) (x : basePoints E ℚ) :
    into E F (rational E F x) = embed E x := by
  unfold into rational embed
  rw [Pt.act_act,Subsingleton.elim (F.val.toRingHom.comp (algebraMap ℚ F)) (Rat.castHom QB)]

theorem finite_division (hd : 0 < d) :
    ∃ T : Set (Reduction.geometric E), T.Finite ∧
      ∀ y, d • y ∈ (embed E).range → ∃ x, y - embed E x ∈ T := by
  have : Module.Finite ℤ (Pt (spread E ℚ)) := finite_generation E ℚ
  apply representatives _ hd
  have ht := PowAPI.finite (variety E) (AlgebraicClosure ℚ) hd
  apply (ht.image (compare E)).subset
  intro y hy
  obtain ⟨x,rfl⟩ := (compare E).surjective y
  refine ⟨x,?_,rfl⟩
  change d • x = 0
  apply (compare E).injective
  rw [map_nsmul,map_zero]
  exact hy

theorem points_mem_iff (F : Fields) (y : (variety E).Point F) :
    y ∈ (up (variety E) ℚ F).range ↔ points E F y ∈ (rational E F).range := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨points E ℚ x,(points_map E (IsScalarTower.toAlgHom ℚ ℚ F) x).symm⟩
  · rintro ⟨a,ha⟩
    obtain ⟨x,rfl⟩ := (points E ℚ).surjective a
    refine ⟨x,(points E F).injective ?_⟩
    rw [up,points_map]
    exact ha

theorem exact_obstructions (hd : 0 < d) :
    ∃ T : Set Fields, T.Finite ∧ (∀ B ∈ T, B ≠ ⊥ ∧ FiniteDimensional ℚ B) ∧
      ∀ (F : Fields) [IsGalois ℚ F], Exponent F d →
        (Saturated (up (variety E) ℚ F) ↔ ∀ B ∈ T, ¬B ≤ F) := by
  obtain ⟨U,hu,hrep⟩ := finite_division E hd
  let V := {P ∈ U | Reduction.field P ≠ ⊥ ∧ d • P ∈ (embed E).range}
  have hv : V.Finite := hu.subset (fun _ h => h.1)
  refine ⟨exceptional E d ∪ (Reduction.field '' V),
    (exceptional_finite E d hd).union (hv.image _),?_,?_⟩
  · rintro _ (⟨P,⟨_,hne⟩,rfl⟩ | ⟨P,⟨_,hne,_⟩,rfl⟩) <;> exact ⟨hne, field_degree E P⟩
  intro F _ he
  constructor
  · intro hs B hB
    rcases hB with hB | ⟨P,⟨_,hne,x,hx⟩,rfl⟩
    · exact (old_iff_avoids E d F he).mp
        ((old_iff E ℚ F).mp (saturated_old _ hs)) B hB
    intro hsub
    obtain ⟨y,rfl⟩ := (field_iff P F).mp hsub
    obtain ⟨z,rfl⟩ := (points E F).surjective y
    apply hne
    apply (field_bot F _).mpr
    apply (points_mem_iff E F z).mp
    apply hs z d (by exact_mod_cast hd.ne')
    apply (points_mem_iff E F _).mpr
    refine ⟨x,?_⟩
    have hi : Function.Injective (into E F) := Pt.act_injective _
    apply hi
    rw [into_rational E F x,map_zsmul,map_zsmul,natCast_zsmul]
    exact hx
  · intro ha y n hn hny
    have ho := (old_iff_avoids E d F he).mpr (fun B hb => ha B (Or.inl hb))
    have hy := division_exponent (variety E) he ((old_iff E ℚ F).mpr ho) y n hn hny
    have hm := (points_mem_iff E F _).mp hy
    rw [map_nsmul] at hm
    obtain ⟨z,hz⟩ := hm
    let a := points E F y
    have h : d • into E F a ∈ (embed E).range := by
      refine ⟨z,?_⟩
      unfold a
      rw [← map_nsmul, ← hz]
      exact (into_rational E F z).symm
    obtain ⟨x,hx⟩ := hrep _ h
    let w := a - rational E F x
    have hw : into E F w ∈ U := by
      unfold w
      rw [map_sub,into_rational E F x]
      exact hx
    have he' : d • into E F w ∈ (embed E).range := by
      unfold w
      rw [map_sub,into_rational E F x,smul_sub]
      exact (embed E).range.sub_mem h ⟨d • x,map_nsmul ..⟩
    have hb : Reduction.field (into E F w) = ⊥ := by
      by_contra hne
      exact ha _ (Or.inr ⟨_,⟨hw,hne,he'⟩,rfl⟩) ((field_iff _ F).mpr ⟨w,rfl⟩)
    obtain ⟨b,hb'⟩ := (field_bot F w).mp hb
    apply (points_mem_iff E F y).mpr
    refine ⟨b + x,?_⟩
    rw [map_add,hb']
    exact sub_add_cancel ..

theorem stable_of_saturated (K : Type) [Field K] [NumberField K]
    (hs : Saturated (up (variety E) ℚ K)) :
    Stable E ℚ K ↔ rank E ℚ = rank E K := by
  refine ⟨fun h => h.2.1,?_⟩
  intro hr
  let : MW := SAV.mordellWeil
  have := MW.fg (variety E) K
  apply stable_of_onto
  apply saturated_onto _ hs ((variety E).map_injective _)
  rw [points_finrank,points_finrank]
  exact hr

theorem throughout (hd : 0 < d) :
    ∃ T : Set Fields, T.Finite ∧ (∀ B ∈ T, B ≠ ⊥ ∧ FiniteDimensional ℚ B) ∧
      ∀ (F : Fields) [NumberField F] [IsGalois ℚ F], Exponent F d →
        (∀ B ∈ T, ¬B ≤ F) →
        ∀ J : IntermediateField ℚ F,
          (Stable E ℚ J ↔ rank E ℚ = rank E J) ∧
          ∀ (q : ℕ) [Fact q.Prime], Stable E ℚ J ↔
            ∃ j, Count.step (variety E) J q j < q^(rank E ℚ + 1) := by
  obtain ⟨T,ht,hb,h⟩ := exact_obstructions E hd
  refine ⟨T,ht,hb,?_⟩
  intro F _ _ he ha J
  have hs := saturated_intermediate (variety E) ((h F he).mpr ha) J
  have hJ := stable_of_saturated E J hs
  refine ⟨hJ,?_⟩
  intro q _
  rw [hJ,← rank_le_iff]
  exact ⟨fun u => u.ge,fun u => le_antisymm (rank_mono E ℚ J) u⟩

theorem rank_to_points (hd : 0 < d) :
    ∃ T : Set Fields, T.Finite ∧ (∀ B ∈ T, B ≠ ⊥ ∧ FiniteDimensional ℚ B) ∧
      ∀ (F : Fields) [NumberField F] [IsGalois ℚ F], Exponent F d →
        (∀ B ∈ T, ¬B ≤ F) → rank E ℚ = rank E F → AllStable E F := by
  obtain ⟨T,ht,hb,h⟩ := exact_obstructions E hd
  refine ⟨T,ht,hb,?_⟩
  intro F _ _ he ha hr
  have hs := (stable_of_saturated E F ((h F he).mpr ha)).mpr hr
  have hh := (points_onto_iff E (IsScalarTower.toAlgHom ℚ ℚ F)).mpr hs.1
  exact ⟨hs,fun B => stable_of_onto E ℚ B (intermediate (variety E) ℚ F hh B)⟩

theorem uniform_iff (hd : 0 < d) :
    ∃ T : Set Fields, T.Finite ∧ (∀ B ∈ T, B ≠ ⊥ ∧ FiniteDimensional ℚ B) ∧
      ∀ (F : Fields) [NumberField F] [IsGalois ℚ F], Exponent F d →
        (∀ B ∈ T, ¬B ≤ F) →
        (AllStable E F ↔ rank E ℚ = rank E F) ∧
        ∀ (q : ℕ) [Fact q.Prime], AllStable E F ↔
          ∃ j, Count.step (variety E) F q j < q^(rank E ℚ+1) := by
  obtain ⟨T,ht,hb,h⟩ := rank_to_points E hd
  refine ⟨T,ht,hb,?_⟩
  intro F _ _ he ha
  have e : AllStable E F ↔ rank E ℚ = rank E F :=
    ⟨fun hs => hs.1.2.1, h F he ha⟩
  refine ⟨e,?_⟩
  intro q _
  rw [e, ← rank_le_iff]
  exact ⟨fun u => u.ge,fun u => le_antisymm (rank_mono E ℚ F) u⟩

end ECPoints.Curve

#print axioms ECPoints.Curve.finite_division
#print axioms ECPoints.Curve.exact_obstructions
#print axioms ECPoints.Curve.rank_to_points
#print axioms ECPoints.Curve.uniform_iff
#print axioms ECPoints.Curve.throughout
