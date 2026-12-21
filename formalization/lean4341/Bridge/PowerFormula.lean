import Bridge.PowerRead

/-!
# Exact finite comparison on the primitive frame

At every precision the pairing of any two H-lifts is the generating
character of the alternating star form. Only a left radical identity
and simultaneous rotation are needed to reduce this to the two columns.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5200
namespace ECPoints.Global.PrimitivePair
open ECPoints.RelativeTwist ECPoints.PrimePowerSwitch
open ECPoints.PadicChart Function
open scoped Fin.CommRing Classical

variable {p q N : ℕ} [NeZero N] [NeZero q] (h : N = q*p)
  {A : Type} [AddCommGroup A]
local notation "M" => Tuples (kernel h) A
local notation "T" => translate (A := A) (kernel h) 1
local notation "R" => translate (A := A) (kernel h) 1 ^ q

open ECPoints.PadicChart.TupleLevel (tor killed)
variable (m : ℕ)
local notation "n" => p^(m+1)
local notation "Aₙ" => tor A (p^(m+1))
local notation "V" => Tuples (kernel h) (tor A (p^(m+1)))

open Selmer KummerPreimage Selmer.SwitchRing.Frame
variable {J k : Type} [CommRing J] [StarRing J] [Field k] (C : Cyclo.Data J k N)

namespace Columns
variable {h m C} (Y : Columns h A m C)
local notation "e₀" => (Pi.single (0 : Two) (1 : J))
local notation "e₁" => (Pi.single (1 : Two) (1 : J))
local notation "S" => C.R m

variable {Z : Type*} [AddCommGroup Z] (e : tor A (p^(m+1)) →+ tor A (p^(m+1)) →+ Z)
    (self : ∀ x, e x x = 0) (anti : ∀ x y, e x y = - e y x)

lemma lifts (x : Two → J) : ∃ w, H h m w = Y.τ x := by
  obtain ⟨w,hw⟩ := lift h m Y.div _ (Y.killed x)
  exact ⟨w,up_inj h m hw⟩

lemma rotate (y : Two → J) (z : V) (hz : H h m z = Y.τ y) :
    H h m (translate (kernel h) 1 z) = Y.τ (C.u • y) := by
  rw [Y.root,← hz]
  exact (map_H h (translate (kernel h) 1) (fun _ => rfl) m z).symm

lemma unrotate (y : Two → J) (z : V) (hz : H h m z = Y.τ y) :
    ∃ t, translate (kernel h) 1 t = z ∧ H h m t = Y.τ (star C.u • y) := by
  have eq (w : V) : translate (kernel h) (-1) (translate (kernel h) 1 w) = w := by
    apply Subtype.ext
    funext i
    simp only [translate_apply,neg_add_cancel_right]
  have ht : translate (kernel h) 1 (translate (kernel h) (-1) z) = z := by
    apply Subtype.ext
    funext i
    simp only [translate_apply,add_neg_cancel_right]
  refine ⟨_,ht,Function.LeftInverse.injective eq ?_⟩
  refine (map_H h (translate (kernel h) 1) (fun _ => rfl) m (translate (kernel h) (-1) z)).trans ?_
  erw [ht,hz,← Y.root,← mul_smul,C.unitary,one_smul]

include self anti in
theorem formula (x y : Two → J) (w z : V) (hx : H h m w = Y.τ x) (hy : H h m z = Y.τ y) :
    pair h e m w z = Y.char e (C.fJ m ((form J).pair x y)) := by
  refine vector_induction C Y.digits m (fun b => ∀ v : Two → J, ∀ f g : V,
    H h m f = Y.τ b → H h m g = Y.τ v →
      pair h e m f g = Y.char e (C.fJ m ((form J).pair b v))) ?_ ?_ ?_ ?_ x y w z hx hy
  · intro i v f g hf hg
    have he : H h m f = H h m (col h (Y.X i)) := hf.trans (Y.column i).symm
    rw [compare h m Y.div e _ _ g (congrArg (up h m) he),pair_col,hg]
    exact Y.col_read e self anti i v
  · intro b c hb hc v f g hf hg
    obtain ⟨t,ht⟩ := Y.lifts b
    obtain ⟨s,hs⟩ := Y.lifts c
    have he : H h m f = H h m (t-s) := by rw [hf,map_sub,map_sub,ht,hs]
    have diff : (form J).pair (b-c) v = (form J).pair b v - (form J).pair c v := by
      simp only [form,Pi.sub_apply]
      ring
    rw [compare h m Y.div e _ _ g (congrArg (up h m) he),pair_sub,
      hb _ _ _ ht hg,hc _ _ _ hs hg,diff,map_sub,map_sub]
  · intro b hb v f g hf hg
    obtain ⟨t,ht⟩ := Y.lifts b
    obtain ⟨s,rfl,hs⟩ := Y.unrotate v g hg
    have he : H h m f = H h m (translate (kernel h) 1 t) := hf.trans (Y.rotate b t ht).symm
    have adj : (form J).pair (C.u • b) v = (form J).pair b (star C.u • v) := by
      simp only [form,Pi.smul_apply,smul_eq_mul,StarMul.star_mul,star_star]
      ring
    rw [compare h m Y.div e _ _ _ (congrArg (up h m) he),pair_shift,hb _ _ _ ht hs,adj]
  · intro b v f g hf _
    have he : H h m f = H h m 0 := by rw [hf,Y.vanish,map_zero]
    rw [compare h m Y.div e _ _ g (congrArg (up h m) he),(form J).smul,map_mul,
      (C.ker m _).mpr (dvd_refl _),zero_mul,map_zero,pair,prod_sum]
    exact Finset.sum_eq_zero fun i _ => by
      change e 0 _ = 0
      rw [map_zero]
      rfl

end Columns
end ECPoints.Global.PrimitivePair

#print axioms ECPoints.Global.PrimitivePair.Columns.formula
