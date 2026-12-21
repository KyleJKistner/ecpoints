import Bridge.CyclicOpen

/-!
# Transporting scalar primitives

The cochain formula works with nontrivial action on roots of unity.
It composes on the kernel of the action, where it is independent of
the chosen value of a lift of the conjugating element.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200
namespace ECPoints.Global.Cyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Procyclic Selmer Selmer.Bar Selmer.Primitive Selmer.ScalarRealization
open Function Filter Topology

variable {K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime]
  {z : GK K → GK K → ZMod p}
local notation "χ" => tateLine K p

private theorem cycle (hd : s2 (χ) z = 0) (g h i : GK K) :
    (χ) g * z h i - z (g*h) i + z g (h*i) - z g h = 0 :=
  congrFun (congrFun (congrFun hd g) h) i

private theorem conjugated (g i : GK K) :
    (χ) (MulAut.conj g i) = (χ) i := by
  have e := congrArg (χ) (show (MulAut.conj g i)*g = g*i from inv_mul_cancel_right (g*i) g)
  rw [map_mul,map_mul,mul_comm] at e
  exact mul_left_cancel₀ (show (χ) g ≠ 0 from ((Group.isUnit g).map (χ)).ne_zero) e

theorem translate_mul (hd : s2 (χ) z = 0) (g h i : GK K)
    (hi : (χ) i = 1) (x : ZMod p) :
    translate z (g*h) i x =
      translate z g (MulAut.conj h i) (translate z h i x) := by
  let a := MulAut.conj h i
  let b := MulAut.conj g a
  have ha : a*h = h*i := inv_mul_cancel_right (h*i) h
  have hb : b*g = g*a := inv_mul_cancel_right (g*a) g
  have hc : (χ) b = 1 := (conjugated g a).trans ((conjugated h i).trans hi)
  have he : g*h*i*(g*h)⁻¹ = b := by
    change MulAut.conj (g*h) i = _
    rw [map_mul]
    rfl
  have u := cycle hd g a h
  have v := cycle hd b g h
  rw [ha] at u
  rw [hb,hc,one_mul] at v
  simp only [translate,he,map_mul]
  change (χ) g * (χ) h * x + z b (g*h) - z (g*h) i =
    (χ) g * ((χ) h * x + z a h - z h i) + z b g - z g a
  linear_combination cycle hd g h i + v - u

theorem translate_differential (hd : s2 (χ) z = 0) (g x y : GK K)
    {u v w : ZMod p} (hb : (χ) x * v - w + u = z x y) :
    (χ) (MulAut.conj g x) * translate z g y v - translate z g (x*y) w +
      translate z g x u = z (MulAut.conj g x) (MulAut.conj g y) := by
  let a := MulAut.conj g x
  let b := MulAut.conj g y
  have ha : a*g = g*x := inv_mul_cancel_right (g*x) g
  have hc : (χ) a = (χ) x := conjugated g x
  have hi : b*g = g*y := inv_mul_cancel_right (g*y) g
  have he : g*(x*y)*g⁻¹ = a*b := map_mul (MulAut.conj g) x y
  have j := cycle hd a b g
  have t := cycle hd a g y
  rw [hi,hc] at j
  rw [ha,hc] at t
  rw [conjugated,translate,translate,translate,he]
  change (χ) x * ((χ) g*v + z b g - z g y) - ((χ) g*w + z (a*b) g - z g (x*y)) +
    ((χ) g*u + z a g - z g x) = z a b
  linear_combination (χ) g * hb + cycle hd g x y + j - t

variable {H : Type} [Group H] (r : H →* GK K) {b : H → ZMod p}

theorem translate_primitive (g i : H) (hi : (χ) (r i) = 1)
    (left : s1 ((χ).comp r) b (MulAut.conj g i) g = z (r (MulAut.conj g i)) (r g))
    (right : s1 ((χ).comp r) b g i = z (r g) (r i)) :
    b (MulAut.conj g i) = translate z (r g) (r i) (b i) := by
  have e : r (MulAut.conj g i) = MulAut.conj (r g) (r i) := by
    simp only [MulAut.conj_apply,map_mul,map_inv]
  have t : (MulAut.conj g i)*g = g*i := inv_mul_cancel_right (g*i) g
  rw [s1,MonoidHom.comp_apply,e,conjugated,hi,one_mul,t] at left
  rw [s1,MonoidHom.comp_apply] at right
  rw [translate,← MulAut.conj_apply]
  linear_combination left - right

theorem translate_lc [TopologicalSpace H] (cr : Continuous r)
    (hz : LC₂ (𝓝) z) (g : GK K) (hb : LC₁ (𝓝) b) :
    LC₁ (𝓝) (fun i => translate z g (r i) (b i)) := by
  have h := (ECPoints.LocalCup.lc_iff z).mp hz
  have cf : Continuous (fun i => (g,r i)) := continuous_const.prodMk cr
  have f := h.comp_continuous cf
  have k : Continuous (fun i => (g * r i * g⁻¹, g)) :=
    ((continuous_const.mul cr).mul continuous_const).prodMk continuous_const
  intro i
  filter_upwards [hb i,f.eventually_eq i,(h.comp_continuous k).eventually_eq i] with j hj e₁ e₂
  change z g (r j) = z g (r i) at e₁
  change z (g*r j*g⁻¹) g = z (g*r i*g⁻¹) g at e₂
  rw [translate,translate,hj,e₁,e₂]

theorem translate_pull {J : Type} [Group J] (t : J →* GK K) (u : J →* H)
    (hd : s2 (χ) z = 0) (g : GK K) (he : ∀ a, t a = MulAut.conj g (r (u a)))
    (hb : s1 ((χ).comp r) b = fun x y => z (r x) (r y)) :
    s1 ((χ).comp t) (fun i => translate z g (r (u i)) (b (u i))) =
      fun x y => z (t x) (t y) := by
  funext x y
  rw [s1,MonoidHom.comp_apply,map_mul u,map_mul r,he,he]
  exact translate_differential hd g (r (u x)) (r (u y))
    (congrFun (congrFun hb (u x)) (u y))

end ECPoints.Global.Cyclic

#print axioms ECPoints.Global.Cyclic.translate_mul
#print axioms ECPoints.Global.Cyclic.translate_pull
