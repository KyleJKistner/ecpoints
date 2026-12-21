import Selmer.ArithInvMatch

/-!
# Integral H² at a finite place

One integral lift of a generator of the scalar field cohomology generates
the entire integral H². If the integral functional reads that generator
as a unit, the invariant map is an isomorphism. The calculation allows
nonclosed divided cochains at intermediate stages.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithInv
open Primitive Boundary Filter ContinuousFibre Bar ScalarRealization

variable {Γ S R k : Type*} [CommRing R] [Field k] [Group Γ]
  {θ : R →+* k} {t : R} {ω : Γ →* R} {χ : Γ →* k}
  {N : Γ → Filter Γ} {H : Conditions χ N}

theorem generate (D : Step θ t) (char : ∀ g, θ (ω g) = χ g)
    (lc : LC₁ N ω) (I : H.H2 →ₗ[k] k) (hi : Function.Injective I)
    (z : MixedTrace.cycles ω N) (b : ScalarRealization.cycles χ N)
    (red : ∀ g h, θ (z.val g h) = b.val g h) (unit : I (H.cls b) = 1)
    (x : H2 ω N) : ∃ a : R, x = a • cls ω N z := by
  have step (n : ℕ) (q : R) (nil : q * t^n = 0) (y : Γ → Γ → R)
      (hy : LC₂ N y) (dy : d₂ ω (q • y) = 0) :
      ∃ (a : R) (u : Γ → R), LC₁ N u ∧ q • y = a • z.val + s1 ω u := by
    induction n generalizing q y with
    | zero =>
      rw [pow_zero,mul_one] at nil
      exact ⟨0,0,(c1 R R N).zero_mem,by funext g h; simp [nil,s1]⟩
    | succ n ih =>
      by_cases zero : q = 0
      · exact ⟨0,0,(c1 R R N).zero_mem,by funext g h; simp [zero,s1]⟩
      have cy : (fun g h => θ (y g h)) ∈ ScalarRealization.cycles χ N := by
        apply mem_cycles.mpr
        refine ⟨lc₂_map θ hy,?_⟩
        change MixedTrace.differential ω (q • y) = 0 at dy
        rw [map_smul] at dy
        funext g h j
        rw [red_d₂ char y]
        exact (D.cancel (b := 0) zero
          ((congrFun (congrFun (congrFun dy g) h) j).trans (mul_zero q).symm)).trans
          (map_zero θ)
      let Y : ScalarRealization.cycles χ N := ⟨_,cy⟩
      let c := I (H.cls Y)
      have h : H.cls (Y - c • b) = 0 := by
        apply hi
        rw [map_sub,map_smul,map_sub,map_smul,unit,smul_eq_mul,mul_one,map_zero,sub_self]
      obtain ⟨v,hv,dv⟩ := (H.cls_zero _).mp h
      let V := D.lift ∘ v
      have hV : LC₁ N V := fun g => (hv g).mono fun _ e => congrArg D.lift e
      have eV : θ ∘ V = v := funext fun _ => D.reduced _
      let w := y - D.lift c • z.val - s1 ω V
      have hw : LC₂ N w := (c2 R R N).sub_mem
        ((c2 R R N).sub_mem hy ((c2 R R N).smul_mem _ z.property.1))
        (MixedTrace.cob_mem H.mul lc _ hV).1
      have ew (g j : Γ) : θ (w g j) = 0 := by
        change θ (y g j - D.lift c * z.val g j - s1 ω V g j) = 0
        rw [map_sub,map_sub,map_mul,D.reduced,red,← red_s1 char,eV,sub_eq_zero]
        exact (congrFun (congrFun dv g) j).symm
      let w' := fun g j => D.divide (w g j)
      have e : t • w' = w := funext fun g => funext fun j => D.divided _ (ew g j)
      have dw : d₂ ω ((q*t) • w') = 0 := by
        rw [mul_smul,e]
        change MixedTrace.differential ω (q • (y - D.lift c • z.val - s1 ω V)) = 0
        rw [map_smul,map_sub,map_sub,map_smul,show MixedTrace.differential ω z.val = 0
          from z.property.2,show MixedTrace.differential ω (s1 ω V) = 0 from
          (MixedTrace.cob_mem H.mul lc _ hV).2,smul_zero,sub_zero,sub_zero,← map_smul]
        exact dy
      rw [pow_succ',← mul_assoc] at nil
      obtain ⟨a,u,hu,eu⟩ := ih _ nil w' (lc₂_map D.divide hw) dw
      refine ⟨a + q * D.lift c,u + q • V,
        (c1 R R N).add_mem hu ((c1 R R N).smul_mem _ hV),?_⟩
      have add : s1 ω (u + q • V) = s1 ω u + q • s1 ω V := by
        change FibreSubgroup.coboundary (scalar ω) (u + q • V) = _
        rw [map_add,map_smul]
        rfl
      rw [mul_smul,e] at eu
      unfold w at eu
      rw [smul_sub,smul_sub] at eu
      rw [add,add_smul,mul_smul,sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp eu)]
      abel
  obtain ⟨y,rfl⟩ := cls_surjective ω N x
  obtain ⟨n,hn⟩ := D.nil
  obtain ⟨a,u,hu,e⟩ := step n 1 (by rw [one_mul,hn]) y.val y.property.1
    (by rw [one_smul]; exact y.property.2)
  rw [one_smul] at e
  refine ⟨a,sub_eq_zero.mp ?_⟩
  rw [← map_smul,← map_sub]
  exact (cls_zero _).mpr ⟨u,hu,by
    change s1 ω u = y.val - a • z.val
    rw [e,add_sub_cancel_left]⟩

theorem bijective_of_generate (f : H2 ω N →ₗ[R] R)
    (z : H2 ω N) (gen : ∀ x : H2 ω N, ∃ a : R, x = a • z)
    (unit : IsUnit (f z)) : Function.Bijective f := by
  constructor
  · intro x y h
    obtain ⟨a,rfl⟩ := gen x
    obtain ⟨b,rfl⟩ := gen y
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
    rw [unit.mul_left_inj.mp h]
  · obtain ⟨u,hu⟩ := unit
    intro x
    refine ⟨(x * (↑u⁻¹ : R)) • z,?_⟩
    rw [map_smul,smul_eq_mul,← hu,mul_assoc,Units.inv_mul,mul_one]

end Selmer.ArithInv
#print axioms Selmer.ArithInv.generate
#print axioms Selmer.ArithInv.bijective_of_generate
