import Bridge.PowerLocalFrame

/-!
# The local criterion in the elliptic-curve frame

The character order parameter is p^(d+1) and the inertia image has
cardinality p^(d+1-r), so its generator label is p^r. The input
decomposition is the rank-zero geometric local Kummer presentation in
the signed frame of PrimePowerSwitch.PointPresentation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 150000

namespace ECPoints.PowerLocal
open Selmer Cyclo KummerPreimage KummerControl SwitchRing Frame
open Selmer.SwitchRing.Frame.Arithmetic
open OAI.NumberTheory.RankCircuits.XL North Gal
open PrimePowerSwitch Additive
open scoped Matrix Topology

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes) (d : ℕ)
  (χ : Additive GQ →+ Fin (p.val^(d+1)))
local notation "M" => Coef.standard p.val d
local notation "C" => Coef.Model.C (M)
local notation "B" => ordinary E p (M)

/-- The signed frame and its actual residue projection at q. -/
def signedFrame := baseline (C) χ (B)

def localLevel :=
  Tower.Place.localLevel (atResidue (C) (signedFrame E p d χ)) (loc q)

local notation "L" => MonoidHom.comp (integral (signedFrame E p d χ)) (loc q)
local notation "Q" => localLevel E p q d χ

theorem action_local (g : GLoc q) (x : Two → (M).A) :
    (L) g x = star (C).u ^ label q χ g • ((B) (loc q g) *ᵥ x) :=
  signed_action (C) χ (B) _ _

variable (hne : q ≠ p) (good : Ramification.Good E q)

include hne good in
theorem action_inertia (g : GLoc q) (hg : g ∈ inertia q) (x : Two → (M).A) :
    (L) g x = star (C).u ^ label q χ g • x := by
  rw [action_local,ordinary_inertia E p q hne good _ g hg,Matrix.one_mulVec]

variable {r : ℕ} (hr : r ≤ d) (hp : 3 ≤ p.val)
  (card : Nat.card (projectedInertia q χ) = p.val^(d+1-r))
  (f : GLoc q) (hf : Froben q f)
  {V D : Type*} [AddCommGroup V] [AddCommGroup D] [Module (Coef.standard p.val d).A D]
  {H : GLoc q →* Module.End (Coef.standard p.val d).A D} {geom : GLoc q →* AddMonoid.End V}
  {W : Tower (Coef.standard p.val d).C.π ((integral (signedFrame E p d χ)).comp (loc q)) (𝓝) geom} {B' : Embedding H geom} {P : W.Points B'}
  (Δ : P.Decomposition) (rank : Fintype.card Δ.U = 0)

include hr card in
theorem independent {f f' : GLoc q} (hf : Froben q f) (hf' : Froben q f') :
    ((C).u ^ label q χ f')^(p.val^(d+1-r)) = 1 ↔
      ((C).u ^ label q χ f)^(p.val^(d+1-r)) = 1 := by
  have he : p.val^(d+1) = p.val^r * p.val^(d+1-r) := by
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
  exact frobenius_independent q χ (C) he (pow_pos p.property.pos _)
    (Nat.pow_lt_pow_right p.property.one_lt (by omega)) card (M).primitive hf hf'

include hne good hr hp card hf rank in
/-- Both widths, in the ordinary basis when the chosen coordinates
already put the residual Frobenius into upper Jordan form. -/
theorem signed_criterion
    (shape : (Tate.rep E p).bar.rho (loc q f) = 1 ∨
      ∃ b : ZMod p, b ≠ 0 ∧ (Tate.rep E p).bar.rho (loc q f) = !![1,b;0,1]) :
    Criterion (inertia q) (Δ.positive (Q))
      (((C).u ^ label q χ f)^(p.val^(d+1-r)) = 1) := by
  have he : p.val^(d+1) = p.val^r * p.val^(d+1-r) := by
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
  have hm := pow_pos p.property.pos (d+1-r)
  have hs := Nat.pow_lt_pow_right p.property.one_lt (show r < d+1 by omega)
  rw [order_test (C) he hm (M).primitive]
  obtain ⟨hl,τ,hτ,ht⟩ := inertia_labels q χ he hm hs card
  have htame (x : Two → (M).A) : (L) τ x = star (C).u ^ (p.val^r) • x := by
    rw [action_inertia E p q d χ hne good τ hτ,ht]
  have hram (u : GLoc q) (hu : u ∈ inertia q) :
      ∃ b : ℕ, ∀ x, (L) u x = star (C).u ^ (p.val^r*b) • x := by
    obtain ⟨b,hb⟩ := hl u hu
    exact ⟨b,fun x => by rw [action_inertia E p q d χ hne good u hu,hb]⟩
  have gen := (Curve.arithmetic_degree q f hf).generates
  let F := ((B) (loc q f)).mulVec
  have diff (x : Two → (M).A) (k : Two) (y : (M).A)
      (h : (p.val : (M).A) ∣ Leading.transport E p (M) (loc q f) x k - y) :
      (p.val : (M).A) ∣ F x k - y := by
    have hd := dvd_add (ordinary_congr E p (M) (loc q f) x k) h
    rw [sub_add_sub_cancel] at hd
    exact hd
  rcases shape with h | ⟨b,hb,h⟩
  · exact width_two_criterion (C) rfl (M).primitive hp hr f τ gen hτ (Q) (fun _ => rfl)
      hram htame Δ rank F (label q χ f) (action_local E p q d χ f)
      (fun x k => diff x k _ (Leading.residual E p (M) _ h x k))
  · have ha : (C).ρ (b.val : (M).A) ≠ 0 := by rw [map_natCast,ZMod.natCast_zmod_val]; exact hb
    exact width_one_criterion (C) rfl (M).primitive hp hr f τ gen hτ (Q) (fun _ => rfl)
      hram htame Δ rank F (label q χ f) (action_local E p q d χ f)
      (b.val : (M).A) ha
      (fun x => diff x 0 _ (residual_shear E p (M) _ b h x 0))
      (fun x => diff x 1 _ (residual_shear E p (M) _ b h x 1))

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.independent
#print axioms ECPoints.PowerLocal.signed_criterion
