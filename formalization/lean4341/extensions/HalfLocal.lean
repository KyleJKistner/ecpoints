import HyperbolicTests

/-!
# A single off-diagonal test at each computed site

The first group of rows can be any prescribed basis of the residual
positive image. No cup evaluations between two test columns are needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 6200
noncomputable section
namespace Selmer.ArithDual.Audit
open Module LinearMap
open Filter Boundary Bar ResidualRows ContinuousFibre Primitive ScalarRealization

variable {k W Γ : Type*} [Field k] [StarRing k] [TrivialStar k]
  [AddCommGroup W] [Module k W] [Group Γ] {N : Γ → Filter Γ}
  {L : Γ →* Module.End k W} {χ : Γ →* k} {f : Translation.Form k W}
  (act : LC₁ N L) (H : Conditions χ N)
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
  (I : H.H2 →ₗ[k] k) (P : Positive L N)

abbrev Pos (P : Positive L N) := placeImage L N P.u1

def Cross (b : Basis (Fin (finrank k (Pos P))) k (Pos P)) : Prop :=
  ∃ y : Fin (finrank k (Pos P)) → placeCycles L N,
    ∀ i j, I (localCup act H sim (b i).val ((placeBoundaries L N).mkQ (y j))) =
      if i = j then 1 else 0

variable [FiniteDimensional k (PlaceH1 L N)]

theorem cross_iff (hi : Function.Injective I) (good : P.Good f χ)
    (d : finrank k (PlaceH1 L N) ≤ 2*finrank k (Pos P))
    (b : Basis (Fin (finrank k (Pos P))) k (Pos P)) :
    Function.Injective (localCup act H sim) ↔ Cross act H sim I P b := by
  let B := post I (localCup act H sim)
  constructor
  · intro h
    have hB : Function.Injective B := by
      intro x y e
      apply h
      exact LinearMap.ext fun z => hi (LinearMap.congr_fun e z)
    have inj : Function.Injective (B.domRestrict (Pos P)) :=
      fun _ _ e => Subtype.ext (hB e)
    choose v hv using fun j => right_witness _ inj (b.coord j)
    choose y hy using fun i => (placeBoundaries L N).mkQ_surjective (v i)
    refine ⟨y,fun i j => ?_⟩
    rw [hy]
    change (B.domRestrict (Pos P)).flip (v j) (b i) = _
    rw [hv,Basis.coord_apply,Basis.repr_self_apply]
  · rintro ⟨y,h⟩
    let r := fun i => (b i).val
    let t := fun j => (placeBoundaries L N).mkQ (y j)
    have zero (i j) : B (r i) (r j) = 0 := by
      change I (localCup act H sim (b i).val (b j).val) = 0
      rw [positive_zero act H sim P good _ (b i).property _ (b j).property,map_zero]
    have rev (i j) : B (t i) (r j) = if i = j then 1 else 0 := by
      change I (localCup act H sim (t i) (r j)) = _
      rw [local_symm]
      simpa only [eq_comm (a := j) (b := i)] using h j i
    have hinj := hyperbolic B r t zero h rev d
    intro u v e
    apply hinj
    apply LinearMap.ext
    intro z
    exact congrArg I (LinearMap.congr_fun e z)

theorem exact_size (hi : Function.Injective I) (good : P.Good f χ)
    (d : finrank k (PlaceH1 L N) ≤ 2*finrank k (Pos P))
    (h : Function.Injective (localCup act H sim)) :
    finrank k (PlaceH1 L N) = 2*finrank k (Pos P) := by
  let B := post I (localCup act H sim)
  have hB : Function.Injective B := by
    intro x y e
    exact h (LinearMap.ext fun z => hi (LinearMap.congr_fun e z))
  have iso (x) (hx : x ∈ Pos P) (y) (hy : y ∈ Pos P) : B x y = 0 := by
    change I (localCup act H sim x y) = 0
    rw [positive_zero act H sim P good x hx y hy,map_zero]
  let F : Pos P →ₗ[k] (Pos P).dualAnnihilator :=
    (B.domRestrict (Pos P)).codRestrict _
      (fun x => ((Pos P).mem_dualAnnihilator (B x.val)).mpr (iso _ x.property))
  have inj : Function.Injective F :=
    fun _ _ e => Subtype.ext (hB (congrArg Subtype.val e))
  have le := LinearMap.finrank_le_finrank_of_injective inj
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (Pos P)
  omega

end Selmer.ArithDual.Audit
#print axioms Selmer.ArithDual.Audit.cross_iff
#print axioms Selmer.ArithDual.Audit.exact_size
