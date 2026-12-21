import Bridge.ProcyclicPowerPoints

/-!
# A primitive geometric model for a character of order p^(a+1)

The character is assumed surjective for the field construction.
A separate split construction gives a model for the zero character.
The same model works over all global and local algebraic closures.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400

namespace ECPoints.Global.RelativeVariety
open OAI.NumberTheory.RankCircuits.XL North Reef
open _root_.Selmer.Primitive
open ECPoints.RelativeTwist
open scoped Fin.CommRing Topology Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (a : ℕ)
  (α : Additive North.GQ →+ Fin (p.val ^ (a+1)))
local notation "N₀" => p.val ^ (a+1)
local notation "B₀" => RelativeTwist.kernel (pow_succ p.val a)

def Model := Σ Y : Labels (N₀) α, ImageModel (Curve.model E).agp Y (p.val^a)

def ofLabels (Y : Labels (N₀) α) : Model E p a α :=
  Sigma.mk (β := fun Y : Labels (N₀) α => ImageModel (Curve.model E).agp Y (p.val^a)) Y
    (Classical.choice (exists_image _ Y (p.val^a) (Curve.model E).av))

def model (lc : LC₁ (𝓝) (fun g => α (.ofMul g))) (sur : Function.Surjective α) :
    Model E p a α :=
  ofLabels E p a α (Classical.choice (labels (N₀) α lc sur))

def splitModel : Model E p a 0 := ofLabels E p a 0 (split (N₀))

namespace Model
variable {E p a α} (D : Model E p a α)

def cover : Labels (N₀) α :=
  (show Σ Y : Labels (N₀) α, ImageModel (Curve.model E).agp Y (p.val^a) from D).1

def image : ImageModel (Curve.model E).agp D.cover (p.val^a) :=
  (show Σ Y : Labels (N₀) α, ImageModel (Curve.model E).agp Y (p.val^a) from D).2

def variety : SAV.AbVar ℚ := D.image.variety

variable {K H : Type} [Field K] [Field H] [CharZero K] [CharZero H]
  [IsAlgClosed K] [IsAlgClosed H] (j : North.QB →+* K) (j' : North.QB →+* H)

def points : D.variety.Point K ≃+ Tuples (B₀) (Pt (spread E K)) :=
  ImageModel.points (pow_succ p.val a) E D.image j

theorem natural (b : K →ₐ[ℚ] H) (g : North.GQ) (h : ∀ x, b (j x) = j' (g x))
    (x : D.variety.Point K) (i : Fin (N₀)) :
    (D.points j' (D.variety.map b x)).val i =
      Pt.act b.toRingHom ((D.points j x).val (i - α (.ofMul g))) :=
  ImageModel.points_natural (pow_succ p.val a) E D.image j j' b g h x i


end Model


end ECPoints.Global.RelativeVariety

#print axioms ECPoints.Global.RelativeVariety.model
#print axioms ECPoints.Global.RelativeVariety.splitModel
#print axioms ECPoints.Global.RelativeVariety.Model.points
#print axioms ECPoints.Global.RelativeVariety.Model.natural
