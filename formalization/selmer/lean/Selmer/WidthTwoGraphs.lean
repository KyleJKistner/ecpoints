import Selmer.WidthTwo

/-!
# Transverse planes and the width-two walk

The coordinate form of isotropy is det(u,v) = 0 in k² × k². We derive
the intersections with every scalar graph directly, including the
one-dimensional case, without assuming a parity formula. The arithmetic
construction of the relaxed image and the labels is outside this file.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.WidthTwo
open Module Fintype
open scoped Classical
variable {k ι : Type*} [Field k]

abbrev Local (k : Type*) := (k × k) × (k × k)

/-- The unramified plane. -/
def U (k : Type*) [Field k] : Submodule k (Local k) :=
  LinearMap.ker (LinearMap.snd k _ _)

/-- The graph of multiplication by the label on the second coordinate. -/
def W (b : k) : Submodule k (Local k) :=
  LinearMap.range ((b • LinearMap.id).prod (LinearMap.id : (k × k) →ₗ[k] (k × k)))

def Isotropic (Y : Submodule k (Local k)) : Prop :=
  ∀ x ∈ Y, x.1.1 * x.2.2 = x.1.2 * x.2.1

theorem mem_U (x : Local k) : x ∈ U k ↔ x.2 = 0 := Iff.rfl

theorem mem_W (b : k) (x : Local k) : x ∈ W b ↔ x.1 = b • x.2 := by
  constructor
  · rintro ⟨v,rfl⟩
    rfl
  · exact fun h => ⟨x.2, Prod.ext h.symm rfl⟩

theorem W_dim (b : k) : finrank k (W b) = 2 := by
  unfold W
  rw [LinearMap.finrank_range_of_inj,plane_dim]
  exact fun x y h => congrArg Prod.snd h

theorem W_isotropic (b : k) : Isotropic (W b) := by
  intro x hx
  rw [(mem_W b x).mp hx]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem transverse (b : k) : U k ⊓ W b = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  have hv := (mem_U x).mp hx.1
  exact Prod.ext (by rw [(mem_W _ _).mp hx.2,hv,smul_zero]; rfl) hv

theorem graphs_disjoint {b c : k} (h : b ≠ c) : W b ⊓ W c = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  have e := (mem_W _ _).mp hx.1
  have hv : x.2 = 0 := by
    by_contra hn
    exact h (smul_left_injective k hn (e.symm.trans ((mem_W _ _).mp hx.2)))
  exact Prod.ext (by rw [e,hv,smul_zero]; rfl) hv

private theorem proportional {Y : Submodule k (Local k)} (iso : Isotropic Y)
    {x : Local k} (hx : x ∈ Y) (nz : x.2 ≠ 0) : ∃ c : k, x.1 = c • x.2 := by
  have det := iso x hx
  by_cases h : x.2.1 = 0
  · have h' : x.2.2 ≠ 0 := fun e => nz (Prod.ext h e)
    rw [h,mul_zero] at det
    exact ⟨x.1.2 / x.2.2, by
      simp [Prod.ext_iff,h,(mul_eq_zero.mp det).resolve_right h',div_mul_cancel₀ _ h']⟩
  · refine ⟨x.1.1 / x.2.1,Prod.ext (div_mul_cancel₀ _ h).symm ?_⟩
    change x.1.2 = x.1.1 / x.2.1 * x.2.2
    rw [div_mul_eq_mul_div,det,mul_div_cancel_right₀ _ h]

variable {Y : Submodule k (Local k)}

/-- Every transverse isotropic plane is a scalar graph. This argument
uses the two coordinate vectors and their sum, in every characteristic. -/
theorem graph_of_transverse (dim : finrank k Y = 2) (iso : Isotropic Y)
    (ht : finrank k (Y ⊓ U k : Submodule k (Local k)) = 0) :
    ∃ b : k, Y = W b := by
  let t := (LinearMap.snd k (k × k) (k × k)).comp Y.subtype
  have sur : Function.Surjective t := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (dim.trans (plane_dim k).symm)).mp
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    exact Subtype.ext ((Submodule.eq_bot_iff _).mp (Submodule.finrank_eq_zero.mp ht)
      x.val ⟨x.property,hx⟩)
  have lift (v : k × k) : ∃ u : k × k, (u,v) ∈ Y := by
    obtain ⟨x,hx⟩ := sur v
    obtain rfl := hx
    exact ⟨x.val.1,x.property⟩
  obtain ⟨⟨a,b⟩,hx⟩ := lift (1,0)
  obtain ⟨⟨c,d⟩,hy⟩ := lift (0,1)
  have ex := iso _ hx
  have ey := iso _ hy
  have ez := iso _ (Y.add_mem hx hy)
  simp at ex ey ez
  subst b c
  simp at ez
  subst d
  refine ⟨a, (Submodule.eq_of_le_of_finrank_eq ?_ ((W_dim a).trans dim.symm)).symm⟩
  rintro _ ⟨⟨p,q⟩,rfl⟩
  change (a • (p,q),(p,q)) ∈ Y
  simpa [Prod.smul_mk,mul_comm] using Y.add_mem (Y.smul_mem p hx) (Y.smul_mem q hy)


/-- If the old intersection is a line then *every* graph also meets
the relaxed image in a line. No parity assumption is needed. -/
theorem rank_one_intersection (dim : finrank k Y = 2) (iso : Isotropic Y)
    (one : finrank k (Y ⊓ U k : Submodule k (Local k)) = 1) (b : k) :
    finrank k (Y ⊓ W b : Submodule k (Local k)) = 1 := by
  have ne : Y ⊓ U k ≠ ⊥ := fun e =>
    one_ne_zero (one.symm.trans (Submodule.finrank_eq_zero.mpr e))
  obtain ⟨y,hy,ny⟩ := (Submodule.ne_bot_iff _).mp ne
  have yz := (mem_U _).mp hy.2
  have lt : Y ⊓ W b < Y := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro eq
    have hw : y ∈ Y ⊓ W b := eq.symm ▸ hy.1
    exact ny ((Submodule.eq_bot_iff _).mp (transverse b) y ⟨hy.2,hw.2⟩)
  have upper := Submodule.finrank_lt_finrank_of_lt lt
  have notle : ¬ Y ≤ U k := by
    intro le
    rw [inf_eq_left.mpr le,dim] at one
    contradiction
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp (show ¬ (Y : Set (Local k)) ⊆ U k from notle)
  have nz : x.2 ≠ 0 := nx
  obtain ⟨a,ha⟩ := proportional iso hx nz
  obtain ⟨c,hc⟩ := proportional iso (Y.add_mem hx hy.1) (by simp [yz,nz])
  rw [Prod.fst_add,Prod.snd_add,yz,add_zero,ha] at hc
  have ey : y.1 = (c-a) • x.2 := by
    rw [sub_smul,← hc,add_comm,add_sub_cancel_right]
  have ca : c-a ≠ 0 := by
    intro e
    exact ny (Prod.ext (by rw [ey,e,zero_smul]; rfl) yz)
  let z := x + ((b-a)/(c-a)) • y
  have hz : z.2 = x.2 := by simp [z,yz]
  have hit : z ∈ Y ⊓ W b := by
    refine ⟨Y.add_mem hx (Y.smul_mem _ hy.1),(mem_W _ _).mpr ?_⟩
    rw [hz]
    dsimp only [z,Prod.fst_add,Prod.smul_fst]
    rw [ey,smul_smul,div_mul_cancel₀ _ ca,ha,← add_smul,add_comm,sub_add_cancel]
  have lower : finrank k (Y ⊓ W b : Submodule k (Local k)) ≠ 0 := by
    intro zero
    apply nz
    rw [← hz,(Submodule.eq_bot_iff _).mp (Submodule.finrank_eq_zero.mp zero) z hit]
    rfl
  omega

/-- A single matching index works for all labels selected subsequently.
For positive old intersection the choice of index is immaterial. -/
theorem local_transition (dim : finrank k Y = 2) (iso : Isotropic Y)
    {h u : ℕ} (old : finrank k (Y ⊓ U k : Submodule k (Local k)) = u) (le : u ≤ h) :
    ∃ c : k, ∀ b : k,
      (h-u) + finrank k (Y ⊓ W b : Submodule k (Local k)) = nextHeight h u c b := by
  have bound := Submodule.finrank_mono (inf_le_left : Y ⊓ U k ≤ Y)
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl|rfl|rfl
  · obtain ⟨c,rfl⟩ := graph_of_transverse dim iso old
    refine ⟨c,fun b => ?_⟩
    by_cases e : c = b
    · subst b
      rw [inf_idem,dim]
      simp [nextHeight]
    · simp [nextHeight,e,graphs_disjoint e]
  · refine ⟨0,fun b => ?_⟩
    rw [rank_one_intersection dim iso old]
    simp [nextHeight,Nat.sub_add_cancel le]
  · have eq := Submodule.eq_of_le_of_finrank_eq (inf_le_left : Y ⊓ U k ≤ Y)
      (old.trans dim.symm)
    have inc : Y ≤ U k := inf_eq_left.mp eq
    refine ⟨0,fun b => ?_⟩
    have zero : Y ⊓ W b = ⊥ := eq_bot_mono (inf_le_inf_right _ inc) (transverse b)
    simp [nextHeight,zero]


section Global
variable {V : Type*} [AddCommGroup V] [Module k V] (L : V →ₗ[k] Local k)

/-- The projected columns of the old space, evaluated on its basis. -/
def columns (B : Basis ι k ((U k).comap L)) (i : ι) := (L (B i).val).1

theorem columns_rank (B : Basis ι k ((U k).comap L)) :
    finrank k (LinearMap.range L ⊓ U k : Submodule k (Local k)) = rk (columns L B) := by
  let i := LinearMap.inl k (k × k) (k × k)
  let f := L.domRestrict ((U k).comap L)
  have he : i ∘ columns L B = f ∘ B := by
    funext j
    exact Prod.ext rfl (show (L (B j).val).2 = 0 from (B j).property).symm
  have hi : Function.Injective i := LinearMap.inl_injective
  rw [rk,(Submodule.equivMapOfInjective i hi _).finrank_eq, Submodule.map_span,
    ← Set.range_comp, he, Set.range_comp, ← Submodule.map_span, B.span_eq, Submodule.map_top,
    LinearMap.range_domRestrict, Submodule.map_comap_eq]

variable [FiniteDimensional k V]

/-- Rank-nullity on the inverse image of any local condition. -/
theorem condition_dimension (D : Submodule k (Local k)) :
    finrank k (D.comap L) = finrank k (LinearMap.ker L) +
      finrank k (LinearMap.range L ⊓ D : Submodule k (Local k)) := by
  have rel := (L.domRestrict (D.comap L)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,Submodule.map_comap_eq,LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe (LinearMap.ker_le_comap L)).finrank_eq,add_comm] at rel
  exact rel.symm

/-- The global jump derived from a relaxed localization map, a basis of
the old space, and exactly the two local hypotheses on its image. -/
theorem jump [Fintype ι] (B : Basis ι k ((U k).comap L))
    (dim : finrank k (LinearMap.range L) = 2) (iso : Isotropic (LinearMap.range L)) :
    ∃ c : k, ∀ b : k, finrank k ((W b).comap L) =
      nextHeight (card ι) (rk (columns L B)) c b := by
  have old := condition_dimension L (U k)
  rw [finrank_eq_card_basis B,columns_rank L B] at old
  obtain ⟨c,hc⟩ := local_transition dim iso (columns_rank L B)
    (show rk (columns L B) ≤ card ι by omega)
  refine ⟨c,fun b => ?_⟩
  rw [condition_dimension,← hc b,show card ι - rk (columns L B) = finrank k (LinearMap.ker L)
    by omega]

end Global

/-- The relaxed planes can vary arbitrarily with the matrix before the
label is sampled. Only their old intersection ranks enter the law. -/
theorem planes_transition [Fintype ι] [Fintype k]
    (planes : (ι → k × k) → Submodule k (Local k))
    (dim : ∀ A, finrank k (planes A) = 2) (iso : ∀ A, Isotropic (planes A))
    (old : ∀ A, finrank k (planes A ⊓ U k : Submodule k (Local k)) = rk A)
    (f : ℕ → ℚ) :
    (∑ A : ι → k × k, ∑ b : k,
      f (card ι - rk A + finrank k (planes A ⊓ W b : Submodule k (Local k)))) /
      ((card (ι → k × k) : ℚ) * card k) =
        P (card k) (P (card k) f) (card ι) := by
  have jumps (A : ι → k × k) := local_transition (dim A) (iso A) (old A)
    (show rk A ≤ card ι from finrank_range_le_card A)
  refine Eq.trans ?_ (exact_transition (fun A => (jumps A).choose) f)
  congr 1
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun b _ =>
    congrArg f ((jumps A).choose_spec b)

end Selmer.WidthTwo

#print axioms Selmer.WidthTwo.W_dim
#print axioms Selmer.WidthTwo.W_isotropic
#print axioms Selmer.WidthTwo.transverse
#print axioms Selmer.WidthTwo.graphs_disjoint
#print axioms Selmer.WidthTwo.graph_of_transverse
#print axioms Selmer.WidthTwo.rank_one_intersection
#print axioms Selmer.WidthTwo.local_transition
#print axioms Selmer.WidthTwo.columns_rank
#print axioms Selmer.WidthTwo.condition_dimension
#print axioms Selmer.WidthTwo.jump
#print axioms Selmer.WidthTwo.planes_transition

