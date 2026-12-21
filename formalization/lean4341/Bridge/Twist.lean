import Bridge.Norm
import Bridge.Model

/-!
# One twisted frame, before choosing the switches or local conditions

Both the curve and the coefficient ring are instantiated. The frame is
uniquely determined by the two geometric columns. It carries the transport
identity for every finite family of switches, without any duality premise.
The second theorem records the conditional presentation separately.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
namespace ECPoints.Tate

open OAI.NumberTheory.RankCircuits.XL North
open Selmer KummerPreimage KummerPreimage.Tower Primitive
open Selmer.SwitchRing.Frame Arithmetic
open Filter WeierstrassCurve Additive
open scoped Topology Matrix

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (χ : Additive GQ →+ Fin p.val) (lc : LC₁ (𝓝) (fun g => χ (ofMul g)))

abbrev model := Coef.prime p.val

theorem unique_frame :
    let J := (model p).A
    let C := (model p).C
    let c := (model p).complete
    let D₀ := data E p
    letI := tupleModule C D₀.prime (Geom E)
    let U := tupleModel C D₀.prime (Geom E)
    let D := pointData (U.plain D₀ c) χ lc
    let f := D₀.coefficient C c
    let a := baseline C χ (baseMatrices D₀.action D₀.basis f)
    ∃! e : (Two → J) ≃ₗ[J] D.T,
      D.frameMatrix e = a ∧
      HasDet a (f.toMonoidHom.comp (character p)) ∧
      (∀ i, e (Pi.single i 1) = U.columns D₀ c i) ∧
      (∀ x, D.tower.t 1 (e x) = (D.first (C.ρ ∘ x)).val) ∧
      ∃ act : ∀ g x, e (a g *ᵥ x) = D.action g (e x),
        ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : ι → Additive GQ →+ Fin p.val),
        TupleTransport C D₀ c χ ψ lc U a e act := by
  intro J C c D₀
  let := tupleModule C D₀.prime (Geom E)
  intro U D f a
  let P := levels E p
  obtain ⟨e,he,det,hcol,hfirst,act,_⟩ := of_columns (ι := Unit)
    D₀.basis D₀.action f D (U.columns D₀ c) χ
    P.integral P.alternating P.nonzero (character p) P.equivariant (D₀.star_fixed C f)
    (U.first_columns D₀ c) (U.signed_columns D₀ c f χ lc)
  refine ⟨e,⟨he,det,hcol,hfirst,act,?_⟩,?_⟩
  · intro ι ft de ψ
    exact transport C D₀ c χ ψ lc U a e act
  · intro e' h'
    apply LinearEquiv.ext
    intro x
    rw [expand_two e' x,expand_two e x,h'.2.2.1,h'.2.2.1,hcol,hcol]

theorem presentation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : ι → Additive GQ →+ Fin p.val)
    {m r : ℕ} (hm : 0 < m) (bound : m ≤ (p.val-1)*r) :
    let C := (model p).C
    let c := (model p).complete
    let D₀ := data E p
    letI := tupleModule C D₀.prime (Geom E)
    let U := tupleModel C D₀.prime (Geom E)
    let D := pointData (U.plain D₀ c) χ lc
    let f := D₀.coefficient C c
    Presentations C hm D₀.basis D₀.action (character p) f χ ψ D (U.columns D₀ c) bound
      (D₀.multiplier C f r (character p)) (D₀.multiplier_reduce C f r (character p) bound) :=
  (simultaneous E p (model p).C hm (model p).complete χ ψ lc bound).2

end ECPoints.Tate
#print axioms ECPoints.Tate.unique_frame
#print axioms ECPoints.Tate.presentation
