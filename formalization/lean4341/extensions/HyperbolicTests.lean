import TestEuler

/-!
# Local pairing detection with half-sized tables

The supplied positive chart forces the upper-left block to be zero.
The bottom-right block can be arbitrary. The single off-diagonal
matrix with positive rows suffices, and is also necessary.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
noncomputable section
namespace Selmer.ArithDual.Audit
open Module LinearMap
section
variable {k X : Type*} [Field k] [AddCommGroup X] [Module k X]

theorem hyperbolic [FiniteDimensional k X] (B : X →ₗ[k] X →ₗ[k] k)
    {m : ℕ} (x y : Fin m → X)
    (zero : ∀ i j, B (x i) (x j) = 0)
    (pair : ∀ i j, B (x i) (y j) = if i = j then 1 else 0)
    (rev : ∀ i j, B (y i) (x j) = if i = j then 1 else 0)
    (size : finrank k X ≤ 2*m) : Function.Injective B := by
  let z := fun i => y i - ∑ j, B (y i) (y j) • x j
  let rows : Fin m ⊕ Fin m → X := Sum.elim x z
  let cols : Fin m ⊕ Fin m → X := Sum.elim y x
  apply pair_injective B LinearMap.id rows cols _ (by simp; omega)
  rintro (i|i) (j|j)
  · simp [rows,cols,pair]
  · simp [rows,cols,zero]
  · simp [rows,cols,z,map_sum,LinearMap.sum_apply,pair,smul_eq_mul,mul_ite]
  · simp [rows,cols,z,map_sum,LinearMap.sum_apply,rev,zero]

end

open Filter Boundary Bar ResidualRows ContinuousFibre Primitive ScalarRealization
variable {k W Γ : Type*} [Field k] [StarRing k] [TrivialStar k]
  [AddCommGroup W] [Module k W] [Group Γ] {N : Γ → Filter Γ}
  {L : Γ →* Module.End k W} {χ : Γ →* k} {f : Translation.Form k W}
  (act : LC₁ N L) (H : Conditions χ N)
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)

theorem local_symm (x y : PlaceH1 L N) :
    localCup act H sim x y = localCup act H sim y x := by
  obtain ⟨a,rfl⟩ := (placeBoundaries L N).mkQ_surjective x
  obtain ⟨b,rfl⟩ := (placeBoundaries L N).mkQ_surjective y
  rw [localCup_apply,localCup_apply,eq_comm,← sub_eq_zero,← map_sub]
  apply (H.cls_zero _).mpr
  refine ⟨fun g => f.pair (a.val g) (b.val g),?_,?_⟩
  · intro g
    exact ((a.property.1 g).and (b.property.1 g)).mono fun _ hi => congrArg₂ f.pair hi.1 hi.2
  · change s1 χ _ = cup11 f L b.val a.val - cup11 f L a.val b.val
    funext g h
    have ev (z : placeCycles L N) : z.val (g*h) = L g (z.val h) + z.val g := by
      have r : L g (z.val h) - z.val (g*h) + z.val g = 0 :=
        congrFun (congrFun z.property.2 g) h
      apply sub_eq_zero.mp
      rw [show z.val (g*h) - (L g (z.val h) + z.val g) =
        -(L g (z.val h) - z.val (g*h) + z.val g) by abel,r,neg_zero]
    simp only [s1,cup11,Pi.sub_apply,ev,f.add,Bar.add_right,sim]
    rw [f.skew (b.val g) (L g (a.val h)),star_trivial]
    abel

theorem positive_zero (P : Positive L N) (good : P.Good f χ)
    (x : PlaceH1 L N) (hx : x ∈ placeImage L N P.u1)
    (y : PlaceH1 L N) (hy : y ∈ placeImage L N P.u1) :
    localCup act H sim x y = 0 := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  change a.val ∈ P.u1 at ha
  change b.val ∈ P.u1 at hb
  rw [localCup_apply]
  apply (H.cls_zero _).mpr
  rcases good with ⟨U,s,iso,_,valU,_⟩|⟨_,kill⟩
  · refine ⟨0,(c1 k k N).zero_mem,?_⟩
    change s1 χ 0 = cup11 f L a.val b.val
    funext g h
    rw [cup11,iso _ (valU _ ha g) _ (s g _ (valU _ hb h))]
    simp [s1]
  · exact kill _ ha _ hb
end Selmer.ArithDual.Audit
#print axioms Selmer.ArithDual.Audit.hyperbolic
#print axioms Selmer.ArithDual.Audit.local_symm
#print axioms Selmer.ArithDual.Audit.positive_zero
