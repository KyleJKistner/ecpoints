import Bridge.ProcyclicSchemePoints

/-!
# An abelian variety attached to any continuous order-p character

The model exists for every rational elliptic curve, including trivial
characters and p = 2. Over every algebraically closed extension of ℚ,
its point group is the augmentation subgroup with the prescribed
Galois action. The same model and labelling work over all completions.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400

namespace ECPoints.Global.CyclotomicVariety
open OAI.NumberTheory.RankCircuits.XL North Reef
open Selmer.Primitive Selmer.SwitchRing.Frame.Arithmetic
open scoped Fin.CommRing Topology

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (α : Additive North.GQ →+ Fin p.val)

def Model := Σ Y : Labels p α, ImageModel (Curve.model E).agp Y

/-- A choice of a single geometric model for all the realizations. -/
def model (lc : LC₁ (𝓝) (fun g => α (.ofMul g))) : Model E p α :=
  let Y := Classical.choice (labels p α lc)
  Sigma.mk (β := fun Y : Labels p α => ImageModel (Curve.model E).agp Y) Y
    (Classical.choice (exists_image _ Y (Curve.model E).av))

namespace Model
variable {E p α} (D : Model E p α)

def cover : Labels p α := (show Σ Y : Labels p α, ImageModel (Curve.model E).agp Y from D).1

def image : ImageModel (Curve.model E).agp D.cover :=
  (show Σ Y : Labels p α, ImageModel (Curve.model E).agp Y from D).2

def variety : SAV.AbVar ℚ := D.image.variety

variable {K H : Type} [Field K] [Field H] [CharZero K] [CharZero H]
  [IsAlgClosed K] [IsAlgClosed H] (j : North.QB →+* K) (j' : North.QB →+* H)

def points : D.variety.Point K ≃+ Tuples p.val (Pt (spread E K)) :=
  ImageModel.points E D.image j

theorem natural (b : K →ₐ[ℚ] H) (g : North.GQ) (h : ∀ x, b (j x) = j' (g x))
    (x : D.variety.Point K) (i : Fin p.val) :
    (D.points j' (D.variety.map b x)).val i =
      Pt.act b.toRingHom ((D.points j x).val (i - α (.ofMul g))) :=
  ImageModel.points_natural E D.image j j' b g h x i


end Model

/-- Existential statement exposing only the SAV variety and its coordinates. -/
theorem exists_twist (lc : LC₁ (𝓝) (fun g => α (.ofMul g))) :
    ∃ A : SAV.AbVar ℚ,
    ∃ k : ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K], (North.QB →+* K) →
      (A.Point K ≃+ Tuples p.val (Pt (spread E K))),
    ∀ {K H : Type} [Field K] [Field H] [CharZero K] [CharZero H]
      [IsAlgClosed K] [IsAlgClosed H] (j : North.QB →+* K) (j' : North.QB →+* H)
      (b : K →ₐ[ℚ] H) (g : North.GQ), (∀ y, b (j y) = j' (g y)) →
      ∀ (x : A.Point K) (i : Fin p.val),
        (k j' (A.map b x)).val i = Pt.act b.toRingHom ((k j x).val (i - α (.ofMul g))) := by
  let D := model E p α lc
  exact ⟨D.variety,fun j => D.points j,fun j j' b g h x i => D.natural j j' b g h x i⟩

end ECPoints.Global.CyclotomicVariety

#print axioms ECPoints.Global.CyclotomicVariety.model
#print axioms ECPoints.Global.CyclotomicVariety.Model.points
#print axioms ECPoints.Global.CyclotomicVariety.Model.natural
#print axioms ECPoints.Global.CyclotomicVariety.exists_twist
