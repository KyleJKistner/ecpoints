import Selmer.ArithInv

/-!
# Generation of integral compact H³

A specified continuous three-cycle whose reduction generates the top
compact cohomology generates it at the full precision. Division of a
cycle need not produce another cycle. The induction instead keeps a
multiplier q and only requires the multiple to be a cycle.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithInv
open Primitive Boundary Filter ContinuousFibre RawFibre ScalarRealization
  ScalarRealization.Compact ResidualRows Subcomplex

variable {Γ S R k : Type*} [CommRing R] [Field k] [Group Γ]
  {θ : R →+* k} {t : R} {ω : Γ →* R} {χ : Γ →* k}
  {N : Γ → Filter Γ} {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)}
  {H : Conditions χ N} {K : ∀ v, Conditions (χ.comp (A.loc v)) (O v)}

def Spans (A : Sites Γ S) (ω : Γ →* R) (N : Γ → Filter Γ)
    (O : ∀ v, A.D v → Filter (A.D v)) (z : A.Top R) : Prop :=
  z ∈ Z A ω N O ∧ ∀ x ∈ Z A ω N O, ∃ a : R, x - a • z ∈ B A ω N O

theorem local_closed [DecidableEq S] (v : S)
    (z : MixedTrace.cycles (ω.comp (A.loc v)) (O v)) :
    A.atPlace v z.val ∈ Z A ω N O := by
  refine ⟨(c3 R R N).zero_mem,?_,map_zero _,?_⟩
  · intro w
    by_cases h : w = v
    · subst w
      simpa only [Sites.atPlace,Pi.single_eq_same] using
        (show LC₂ (O v) z.val from z.property.1)
    · simpa only [Sites.atPlace,Pi.single_eq_of_ne h] using
        (show LC₂ (O w) (0 : A.D w → A.D w → R) from (c2 R R (O w)).zero_mem)
  · intro w g h i
    by_cases hw : w = v
    · subst w
      simp only [Sites.atPlace,Pi.single_eq_same]
      exact congrFun (congrFun (congrFun (show d₂ (ω.comp (A.loc v)) z.val = 0 from
        z.property.2) g) h) i
    · simp [Sites.atPlace,hw,d₂]

private def Continuous (N : Γ → Filter Γ) (O : ∀ v, A.D v → Filter (A.D v))
    (x : A.Top R) : Prop := LC₃ N x.1 ∧ ∀ v, LC₂ (O v) (x.2 v)

private theorem reduced_closed (D : Step θ t) (char : ∀ g, θ (ω g) = χ g)
    (x : A.Top R) (hx : Continuous (A := A) N O x) {q : R} (nz : q ≠ 0)
    (closed : q • x ∈ Z A ω N O) :
    top A θ x ∈ Z A χ N O := by
  refine ⟨lc₃_map θ hx.1,fun v => lc₂_map θ (hx.2 v),?_,?_⟩
  · have h : d₃ ω (q • x.1) = 0 := closed.2.2.1
    rw [map_smul] at h
    funext g i j l
    have e : q * d₃ ω x.1 g i j l = 0 :=
      congrFun (congrFun (congrFun (congrFun h g) i) j) l
    have eq := (D.cancel (b := 0) nz (e.trans (mul_zero q).symm)).trans (map_zero θ)
    simpa only [top,d₃,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_sub,map_mul,char,
      Pi.zero_apply] using eq
  · intro v g i j
    have h : MixedTrace.differential (ω.comp (A.loc v)) (q • x.2 v) g i j =
        q * x.1 (A.loc v g) (A.loc v i) (A.loc v j) := closed.2.2.2 v g i j
    rw [map_smul] at h
    exact (red_d₂ (θ := θ) (ω := ω.comp (A.loc v)) (χ := χ.comp (A.loc v))
      (fun g => char (A.loc v g)) (x.2 v) g i j).trans (D.cancel nz h)

private theorem divide_table (D : Step θ t)
    (x : A.Top R) (hx : Continuous (A := A) N O x) (zero : top A θ x = 0) :
    ∃ y : A.Top R, Continuous (A := A) N O y ∧ t • y = x := by
  refine ⟨(fun g i j => D.divide (x.1 g i j),fun v g i => D.divide (x.2 v g i)),
    ⟨lc₃_map D.divide hx.1,fun v => lc₂_map D.divide (hx.2 v)⟩,Prod.ext ?_ ?_⟩
  · funext g i j
    exact D.divided _ (congrArg (fun z : A.Top k => z.1 g i j) zero)
  · funext v g i
    exact D.divided _ (congrArg (fun z : A.Top k => z.2 v g i) zero)

namespace Control
variable (C : Control (A := A) θ ω H K) (D : Step θ t)

include C D in
theorem lift_boundary {x : A.Top k} (hx : x ∈ B A χ N O) :
    ∃ y ∈ B A ω N O, top A θ y = x := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  refine ⟨_,⟨fun g i => D.lift (a g i),fun v g => D.lift (b v g),lc₂_map D.lift ha,
    fun v g => (hb v g).mono fun _ e => congrArg D.lift e,rfl⟩,?_⟩
  simp only [C.reduce_boundary,Function.comp_def,D.reduced]

include C D in
theorem spans {z : A.Top R} (hz : z ∈ Z A ω N O)
    (h : Spans A χ N O (top A θ z)) : Spans A ω N O z := by
  have closed := boundaries_closed ω H.mul (fun v => (K v).mul) C.lc C.cont
  have step (n : ℕ) (q : R) (nil : q * t^n = 0) (x : A.Top R)
      (hx : Continuous (A := A) N O x) (cx : q • x ∈ Z A ω N O) :
      ∃ a : R, q • x - a • z ∈ B A ω N O := by
    induction n generalizing q x with
    | zero =>
      rw [pow_zero,mul_one] at nil
      exact ⟨0,by rw [nil,zero_smul,zero_smul,sub_zero]; exact (B A ω N O).zero_mem⟩
    | succ n ih =>
      by_cases zero : q = 0
      · exact ⟨0,by rw [zero,zero_smul,zero_smul,sub_zero]; exact (B A ω N O).zero_mem⟩
      obtain ⟨c,hc⟩ := h.2 _ (reduced_closed D C.char x hx zero cx)
      obtain ⟨b,hb,eb⟩ := C.lift_boundary D hc
      let w := x - D.lift c • z - b
      have cw : q • w ∈ Z A ω N O := by
        unfold w
        rw [smul_sub,smul_sub]
        exact (Z A ω N O).sub_mem ((Z A ω N O).sub_mem cx
          ((Z A ω N O).smul_mem _ ((Z A ω N O).smul_mem _ hz)))
          ((Z A ω N O).smul_mem _ (closed hb))
      have hw : Continuous (A := A) N O w := by
        have u := (Z A ω N O).add_mem ((Z A ω N O).smul_mem (D.lift c) hz) (closed hb)
        unfold w
        rw [sub_sub]
        exact ⟨(c3 R R N).sub_mem hx.1 u.1,
          fun v => (c2 R R (O v)).sub_mem (hx.2 v) (u.2.1 v)⟩
      have sub (u v : A.Top R) : top A θ (u-v) = top A θ u - top A θ v := by
        refine Prod.ext ?_ ?_
        · funext g i j; exact map_sub θ _ _
        · funext s g i; exact map_sub θ _ _
      have ew : top A θ w = 0 := by
        unfold w
        rw [sub,sub,top_smul,D.reduced,eb,sub_self]
      obtain ⟨y,hy,ey⟩ := divide_table D w hw ew
      rw [pow_succ',← mul_assoc] at nil
      obtain ⟨a,ha⟩ := ih _ nil y hy (by rw [mul_smul,ey]; exact cw)
      rw [mul_smul,ey] at ha
      refine ⟨q * D.lift c + a,?_⟩
      have e : q • x - (q * D.lift c + a) • z = (q • w - a • z) + q • b := by
        unfold w
        rw [smul_sub,smul_sub,add_smul,mul_smul]
        abel
      rw [e]
      exact (B A ω N O).add_mem ha ((B A ω N O).smul_mem _ hb)
  refine ⟨hz,fun x hx => ?_⟩
  obtain ⟨n,hn⟩ := D.nil
  simpa only [one_smul] using step n 1 (by rw [one_mul,hn]) x ⟨hx.1,hx.2.1⟩
    (by rw [one_smul]; exact hx)

end Control
end Selmer.ArithInv
#print axioms Selmer.ArithInv.Control.spans
