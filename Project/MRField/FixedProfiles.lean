import MRField.AllActions

/-!
# Finitely many joint fixed-group size profiles at a given level
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 660000
namespace MRField.Isogeny
open MRField
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
  {ρ : DiscreteAction G M} {D : AddMonoid.End M}
  (hd : ρ.stable D) (n b : ℕ)

theorem representatives {I X T : Type} [Finite T] (code : X → T)
    (f : I → X → ℕ) (bound : ℕ) (small : ∀ i x, f i x ≤ bound)
    (same : ∀ i x y, code x = code y → f i x = f i y) :
    ∃ s : Finset I, ∀ i, ∃ j ∈ s, f i = f j := by
  choose u hu using fun t : Set.range code => t.prop
  let profile : I → Set.range code → Fin (bound+1) :=
    fun i t => ⟨f i (u t),Nat.lt_succ_of_le (small _ _)⟩
  have hh (i j : I) (e : profile i = profile j) : f i = f j := by
    funext x
    let t : Set.range code := ⟨_,x,rfl⟩
    exact (same i _ _ (hu t)).symm.trans ((congrArg Fin.val (congrFun e t)).trans
      (same j _ _ (hu t)))
  choose pick pick_eq using fun t : Set.range profile => t.prop
  haveI := Fintype.ofFinite (Set.range profile)
  refine ⟨Finset.univ.image pick,fun i => ?_⟩
  let t : Set.range profile := ⟨_,i,rfl⟩
  exact ⟨_,Finset.mem_image_of_mem pick (Finset.mem_univ t),hh i _ (pick_eq t).symm⟩

abbrev Choices (ρ : DiscreteAction G M) (D : AddMonoid.End M) := Σ l, Kernel ρ D l

def fixedBy {l : ℕ} (N : Kernel ρ D l) (b : ℕ) (U : Set G) :=
  {x : level N.parameter b | ∀ g ∈ U, N.action.act g x.val = x.val}

def profile (b : ℕ) (i : Choices ρ D) (U : Set G) : ℕ := Nat.card (fixedBy i.2 b U)

theorem profile_le [Finite D.ker] (hs : Function.Surjective D) (i : Choices ρ D) (U : Set G) :
    profile b i U ≤ Nat.card (level D b) := by
  have hc := i.2.levels_card hs (LiftGap.finite_levels D i.1) b
  have := LiftGap.finite_levels D b
  have : Finite (level i.2.parameter b) := Nat.finite_of_card_ne_zero (by rw [hc]; exact Nat.card_pos.ne')
  exact (Nat.card_le_card_of_injective (fun x : fixedBy i.2 b U => x.val)
    Subtype.val_injective).trans_eq hc

theorem profiles [Finite D.ker] (hd : ρ.stable D) (hs : Function.Surjective D) :
    ∃ s : Finset (Choices ρ D), ∀ i : Choices ρ D, ∃ j ∈ s, profile b i = profile b j := by
  obtain ⟨d,h⟩ := control b hd
  have := LiftGap.finite_levels D d
  have : Finite (AddMonoid.End (level D d)) := Finite.of_injective
    (fun f : AddMonoid.End (level D d) => (f : level D d → level D d)) DFunLike.coe_injective
  let code (U : Set G) := (level.action d hd).act '' U
  refine representatives code (profile b) _ (profile_le b hs) ?_
  intro i U V eq
  have incl (S T : Set G) (e : code S ⊆ code T) : fixedBy i.2 b T ⊆ fixedBy i.2 b S := by
    intro x hx g hg
    obtain ⟨t,ht,htg⟩ := e (Set.mem_image_of_mem _ hg)
    exact (h _ _ htg i.1 i.2 _ x.prop).symm.trans (hx t ht)
  exact congrArg (fun W : Set (level i.2.parameter b) => Nat.card W)
    (Set.Subset.antisymm (incl V U eq.ge) (incl U V eq.le))

end MRField.Isogeny
#print axioms MRField.Isogeny.profiles
