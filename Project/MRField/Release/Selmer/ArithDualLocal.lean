import MRField.Release.Selmer.ArithDualCup

/-!
# Local Tate duality on H¹ with values in the scalar H²

Both quotient maps are explicit. The conditions on the local invariant
and the Tate adjoint are injectivity on cohomology only.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithDual
open Filter Boundary Bar ResidualRows ContinuousFibre Primitive
  ScalarRealization

variable {k W Γ S : Type*} [Field k] [StarRing k] [AddCommGroup W] [Module k W]
  [Group Γ] {N : Γ → Filter Γ} {L : Γ →* Module.End k W}
  {χ : Γ →* k} {f : Translation.Form k W}
  (act : LC₁ N L) (H : Conditions χ N)
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)

def localCycle (x y : placeCycles L N) : cycles χ N :=
  ⟨cup11 f L x.val y.val,mem_cycles.mpr (by
    constructor
    · intro g h
      refine ⟨_,(x.property.1 g).and (act g),_,y.property.1 h,?_⟩
      intro i hi j hj
      change x.val i = x.val g ∧ L i = L g at hi
      change y.val j = y.val h at hj
      rw [cup11,hi.1,hi.2,hj,cup11]
    · change s2 χ (cup11 f L x.val y.val) = 0
      rw [leibniz11 _ _ _ sim,x.property.2,y.property.2]
      funext g h j
      simp [cup21,cup12])⟩

theorem local_left (x : placeCycles L N) (hx : x ∈ placeBoundaries L N)
    (y : placeCycles L N) : H.cls (localCycle act sim x y) = 0 := by
  obtain ⟨u,hu⟩ := hx
  apply (H.cls_zero _).mpr
  refine ⟨cup01 f L u y.val,fun g => (y.property.1 g).mono fun _ h =>
    congrArg (f.pair u) h,?_⟩
  change s1 χ _ = cup11 f L x.val y.val
  rw [hu,leibniz01 _ _ _ sim,y.property.2]
  funext g h
  simp [cup02]

theorem local_right (y : placeCycles L N) (hy : y ∈ placeBoundaries L N)
    (x : placeCycles L N) : H.cls (localCycle act sim x y) = 0 := by
  obtain ⟨u,hu⟩ := hy
  apply (H.cls_zero _).mpr
  refine ⟨-cup10 f L x.val u,?_,?_⟩
  · intro g
    exact ((x.property.1 g).and (act g)).mono fun _ h =>
      by simp only [Pi.neg_apply,cup10,h.1,h.2]
  · change s1 χ _ = cup11 f L x.val y.val
    have e : s1 χ (-cup10 f L x.val u) = -s1 χ (cup10 f L x.val u) := by
      funext g h
      simp only [s1,Pi.neg_apply,mul_neg]
      abel
    rw [hu,e,leibniz10 _ _ _ sim,x.property.2]
    funext g h
    simp [cup20]

variable [TrivialStar k]

def localPair : placeCycles L N →ₗ[k] placeCycles L N →ₗ[k] H.H2 :=
  LinearMap.mk₂ k (fun a b => H.cls (localCycle act sim a b))
    (by
      intro x y z
      rw [← map_add]
      apply congrArg H.cls
      apply Subtype.ext
      funext g h
      exact f.add _ _ _)
    (by
      intro r x z
      rw [← map_smul]
      apply congrArg H.cls
      apply Subtype.ext
      funext g h
      exact f.smul _ _ _)
    (by
      intro x y z
      rw [← map_add]
      apply congrArg H.cls
      apply Subtype.ext
      funext g h
      simp only [localCycle,cup11,Submodule.coe_add,Pi.add_apply,map_add,Bar.add_right])
    (by
      intro r x z
      rw [← map_smul]
      apply congrArg H.cls
      apply Subtype.ext
      funext g h
      simp only [localCycle,cup11,Submodule.coe_smul,Pi.smul_apply,map_smul,
        f.smul_right,star_trivial,smul_eq_mul])

def localCup : PlaceH1 L N →ₗ[k] PlaceH1 L N →ₗ[k] H.H2 :=
  descend (placeBoundaries L N) (placeBoundaries L N) (localPair act H sim)
    (local_left act H sim) (local_right act H sim)

theorem localCup_apply (a b : placeCycles L N) :
    localCup act H sim ((placeBoundaries L N).mkQ a) ((placeBoundaries L N).mkQ b) =
      H.cls (localCycle act sim a b) := rfl

theorem local_radical (I : H.H2 →ₗ[k] k)
    (hi : Function.Injective I) (dual : Function.Injective (localCup act H sim))
    (x : placeCycles L N) (test : ∀ y, I (H.cls (localCycle act sim x y)) = 0) :
    ∃ u, x.val = d0 L u := by
  suffices (placeBoundaries L N).mkQ x = 0 from
    (Submodule.Quotient.mk_eq_zero _).mp this
  apply dual
  rw [map_zero]
  apply LinearMap.ext
  intro y
  obtain ⟨b,rfl⟩ := (placeBoundaries L N).mkQ_surjective y
  apply hi
  rw [LinearMap.zero_apply,map_zero,localCup_apply]
  exact test b

variable {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)} (G : Diagram A L N O)
  [Fintype S] (K : ∀ v, Conditions (χ.comp (A.loc v)) (O v))
  (I : ∀ v, (K v).H2 →ₗ[k] k)
  (recip : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) a) = 0)

/-- Passing to scalar local invariants gives precisely the cochain test
in the residual row argument, including its normalization. -/
theorem placeDual (hi : ∀ v, Function.Injective (I v))
    (dual : ∀ v, Function.Injective (localCup (G.action v) (K v)
      (f := f) (fun g => sim (A.loc v g)))) (v : S) :
    PlaceDual (L := L) f (Data.ofLocal A H K G.loc I recip) v := by
  intro x test
  refine local_radical (G.action v) (K v) (fun g => sim (A.loc v g))
    (I v) (hi v) (dual v) x (fun y => ?_)
  rw [← Data.ofLocal_inv A H K G.loc I recip]
  exact test y

end Selmer.ArithDual

#print axioms Selmer.ArithDual.localCup
#print axioms Selmer.ArithDual.local_radical
#print axioms Selmer.ArithDual.placeDual
