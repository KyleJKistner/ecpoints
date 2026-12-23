import MRField.Release.Selmer.RowsDimensions

/-!
# The adjoint of the local Tate pairing on cohomology

The two bar Leibniz rules give vanishing on boundaries on either side.
The sum of the ordinary local pairings therefore gives a linear map on
the quotient H¹ into its dual. In finite dimension, its injectivity
supplies every test functional required by the cochain chase.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ResidualRows
open Filter Primitive Bar Boundary RawFibre Subcomplex ContinuousFibre

variable {k V Γ S : Type*} [Field k] [StarRing k] [AddCommGroup V] [Module k V] [Group Γ]
  {A : Sites Γ S} {L : Γ →* Module.End k V} {M : ∀ v, A.D v → Filter (A.D v)}
  {N : Γ → Filter Γ} {χ : Γ →* k} {tr : A.Top k →ₗ[k] k} {f : Translation.Form k V}
  (act : ∀ v, LC₁ (M v) (L.comp (A.loc v)))
  (kill : Descends A χ tr N M)
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)

include act kill sim in
theorem tate_boundary_right {a : AtOne A V} (ca : Cycle A L M a) (w : S → V) :
    tate A L f tr a (bd A L w) = 0 := by
  let x := fun v => cup10 f (L.comp (A.loc v)) (a v) (w v)
  have hx : ∀ v, LC₁ (M v) (x v) := by
    intro v g
    apply ((ca.1 v g).and (act v g)).mono
    intro h e
    simp only [x,cup10,e.1,e.2]
  have dx (v : S) : s1 (χ.comp (A.loc v)) (x v) =
      -cup11 f (L.comp (A.loc v)) (a v) (bd A L w v) := by
    have cv : d1 (L.comp (A.loc v)) (a v) = 0 := congrFun ca.2 v
    unfold x
    rw [leibniz10 _ _ _ (fun g => sim (A.loc v g)), cv]
    funext g j
    simp [cup20,bd]
  have hz : LC₂ N (0 : Γ → Γ → k) := fun _ _ =>
    ⟨Set.univ,univ_mem,Set.univ,univ_mem,fun _ _ _ _ => rfl⟩
  have e : cob A χ 0 x = ((0, fun v =>
      cup11 f (L.comp (A.loc v)) (a v) (bd A L w v)) : A.Top k) := by
    apply Prod.ext
    · funext g h l
      simp [cob,s2,Boundary.d₂]
    · funext v g h
      simp [cob,Sites.restrict₂,dx]
  unfold tate
  rw [← e]
  exact kill 0 x hz hx

variable [TrivialStar k]

def tablePair (A : Sites Γ S) (L : Γ →* Module.End k V) (f : Translation.Form k V)
    (tr : A.Top k →ₗ[k] k) : AtOne A V →ₗ[k] AtOne A V →ₗ[k] k :=
  LinearMap.mk₂ k (tate A L f tr)
    (by
      intro a b h
      unfold tate
      rw [← map_add]
      apply congrArg tr
      apply Prod.ext
      · simp
      · funext v g j
        simp only [cup11,Prod.snd_add,Pi.add_apply,f.add])
    (by
      intro r a h
      unfold tate
      rw [← map_smul]
      apply congrArg tr
      apply Prod.ext
      · simp
      · funext v g j
        simp only [cup11,Prod.smul_snd,Pi.smul_apply,f.smul,smul_eq_mul])
    (by
      intro a h l
      unfold tate
      rw [← map_add]
      apply congrArg tr
      apply Prod.ext
      · simp
      · funext v g j
        simp only [cup11,Prod.snd_add,Pi.add_apply,map_add,Bar.add_right])
    (by
      intro r a h
      unfold tate
      rw [← map_smul]
      apply congrArg tr
      apply Prod.ext
      · simp
      · funext v g j
        simp only [cup11,Prod.smul_snd,Pi.smul_apply,map_smul,f.smul_right,star_trivial,
          smul_eq_mul])

def rightPair (x : localCycles A L M) : LocalH1 A L M →ₗ[k] k :=
  (localBoundaries A L M).liftQ ((tablePair A L f tr x.val).comp
    (localCycles A L M).subtype) (by
      rintro y ⟨w,hw⟩
      change tate A L f tr x.val y.val = 0
      rw [hw]
      exact tate_boundary_right act kill sim x.property w)

def rightPairMap : localCycles A L M →ₗ[k] LocalH1 A L M →ₗ[k] k where
  toFun := rightPair act kill sim
  map_add' x y := by
    apply LinearMap.ext
    intro h
    obtain ⟨z,rfl⟩ := (localBoundaries A L M).mkQ_surjective h
    exact LinearMap.congr_fun (map_add (tablePair A L f tr) x.val y.val) z.val
  map_smul' r x := by
    apply LinearMap.ext
    intro h
    obtain ⟨z,rfl⟩ := (localBoundaries A L M).mkQ_surjective h
    exact LinearMap.congr_fun (map_smul (tablePair A L f tr) r x.val) z.val

def localAdjoint : LocalH1 A L M →ₗ[k] LocalH1 A L M →ₗ[k] k :=
  (localBoundaries A L M).liftQ (rightPairMap act kill sim) (by
    rintro x ⟨w,hw⟩
    apply LinearMap.ext
    intro h
    obtain ⟨z,rfl⟩ := (localBoundaries A L M).mkQ_surjective h
    change tate A L f tr x.val z.val = 0
    rw [hw]
    exact tate_boundary kill sim w z.property)

theorem localAdjoint_apply (x y : localCycles A L M) :
    localAdjoint act kill sim (localClass A L M x) (localClass A L M y) =
      tate A L f tr x.val y.val := rfl

theorem localDuality_of_surjective (h : Function.Surjective (localAdjoint act kill sim)) :
    LocalDuality A L M f tr := by
  intro ℓ hℓ
  let u : LocalH1 A L M →ₗ[k] k := (localBoundaries A L M).liftQ
    (ℓ.comp (localCycles A L M).subtype) (by
      rintro x ⟨w,hw⟩
      change ℓ x.val = 0
      rw [hw]
      exact hℓ w)
  obtain ⟨c,hc⟩ := h u
  obtain ⟨x,rfl⟩ := (localBoundaries A L M).mkQ_surjective c
  exact ⟨x.val,x.property,fun y hy =>
    LinearMap.congr_fun hc (localClass A L M ⟨y,hy⟩)⟩

theorem adjoint_injective_iff :
    Function.Injective (localAdjoint act kill sim) ↔
      ∀ a, Cycle A L M a → (∀ h, Cycle A L M h → tate A L f tr a h = 0) →
        ∃ w, a = bd A L w := by
  constructor
  · intro hi a ha h
    let x : localCycles A L M := ⟨a,ha⟩
    have hz : localClass A L M x = 0 := by
      apply hi
      rw [map_zero]
      apply LinearMap.ext
      intro c
      obtain ⟨y,rfl⟩ := (localBoundaries A L M).mkQ_surjective c
      exact h y.val y.property
    exact (Submodule.Quotient.mk_eq_zero _).mp hz
  · intro h
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro c hc
    obtain ⟨x,rfl⟩ := (localBoundaries A L M).mkQ_surjective c
    rw [Submodule.mem_bot,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact h x.val x.property fun y hy =>
      LinearMap.congr_fun (LinearMap.mem_ker.mp hc) (localClass A L M ⟨y,hy⟩)

variable [FiniteDimensional k (LocalH1 A L M)]

theorem localDuality_of_injective (h : Function.Injective (localAdjoint act kill sim)) :
    LocalDuality A L M f tr := by
  let H := LocalH1 A L M
  let b := Module.finBasis k H
  let e : H ≃ₗ[k] (H →ₗ[k] k) := b.equivFun.trans (b.constr k)
  letI : Module.Finite k (H →ₗ[k] k) := Module.Finite.equiv e
  exact localDuality_of_surjective act kill sim
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.finrank_eq).mp h)

include act kill sim in
theorem localDuality_of_nondegenerate
    (h : ∀ a, Cycle A L M a → (∀ z, Cycle A L M z → tate A L f tr a z = 0) →
      ∃ w, a = bd A L w) :
    LocalDuality A L M f tr :=
  localDuality_of_injective act kill sim ((adjoint_injective_iff act kill sim).mpr h)

end Selmer.ResidualRows

#print axioms Selmer.ResidualRows.localAdjoint
#print axioms Selmer.ResidualRows.localAdjoint_apply
#print axioms Selmer.ResidualRows.localDuality_of_surjective
#print axioms Selmer.ResidualRows.localDuality_of_injective
#print axioms Selmer.ResidualRows.localDuality_of_nondegenerate
