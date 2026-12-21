import Selmer.ArithInvOne

/-!
# Dividing compact boundaries with zero residue

If a compact two-cochain is closed after reduction, its global reduction
is locally trivial. Injectivity of scalar localization makes it principal.
Subtract a lift of this principal compact cocycle. The remaining local
crossed homomorphisms lift by ordinary H¹ surjectivity. The two-cochain
left over is divisible by the uniformizer, with the same differential.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithInv
open Primitive Boundary Filter ContinuousFibre RawFibre Bar ScalarRealization
open ScalarRealization.Compact ResidualRows

variable {Γ S R k : Type*} [CommRing R] [Field k] [Group Γ]
  {θ : R →+* k} {t : R} {ω : Γ →* R} {χ : Γ →* k}
  {N : Γ → Filter Γ} {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)}
  {H : Conditions χ N} {K : ∀ v, Conditions (χ.comp (A.loc v)) (O v)}

/-- The only arithmetic comparison of precisions is surjectivity on
ordinary local H¹ of the scalar twist. The injectivity concerns just the
field and uses the same local embeddings as the original diagram. -/
structure Control (θ : R →+* k) (ω : Γ →* R) (H : Conditions χ N)
    (K : ∀ v, Conditions (χ.comp (A.loc v)) (O v)) : Prop where
  char : ∀ g, θ (ω g) = χ g
  lc : LC₁ N ω
  cont : ∀ v g, Tendsto (A.loc v) (O v g) (N (A.loc v g))
  inj : Function.Injective (LinearMap.pi fun v =>
    ScalarRealization.res (A.loc v) H (K v) (cont v))
  kummer : ∀ v, Function.Surjective (reductionH1
    (ω := ω.comp (A.loc v)) (χ := χ.comp (A.loc v)) (θ := θ)
    (fun g => char (A.loc v g)) (O v))

def boundaryMap (A : Sites Γ S) (ω : Γ →* R) :
    ((Γ → Γ → R) × (∀ v, A.D v → R)) →ₗ[R] A.Top R where
  toFun x := RawFibre.cob A ω x.1 x.2
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · exact map_add (MixedTrace.differential ω) x.1 y.1
    · funext v g h
      simp only [RawFibre.cob,Sites.restrict₂,s1,Prod.fst_add,Prod.snd_add,
        Pi.add_apply,Pi.sub_apply,mul_add]
      abel
  map_smul' r x := by
    refine Prod.ext ?_ ?_
    · exact map_smul (MixedTrace.differential ω) r x.1
    · funext v g h
      simp only [RawFibre.cob,Sites.restrict₂,s1,Prod.smul_fst,Prod.smul_snd,
        Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_add,mul_sub,RingHom.id_apply]
      rw [mul_left_comm]

namespace Control

variable (C : Control (A := A) θ ω H K) (D : Step θ t)

include C in
theorem local_lc (v : S) : LC₁ (O v) (ω.comp (A.loc v)) :=
  fun g => (C.cont v g).eventually (C.lc (A.loc v g))

include C in
theorem reduce_boundary (a : Γ → Γ → R) (b : ∀ v, A.D v → R) :
    top A θ (RawFibre.cob A ω a b) = RawFibre.cob A χ
      (fun g h => θ (a g h)) (fun v => θ ∘ b v) := by
  refine Prod.ext ?_ ?_
  · funext g h i
    exact (red_d₂ C.char a g h i).symm
  · funext v g h
    simp only [top,RawFibre.cob,Sites.restrict₂,s1,MonoidHom.comp_apply,
      Function.comp_apply,Pi.sub_apply,map_sub,map_add,map_mul,C.char]

include C in
theorem principal_of_closed (a : Γ → Γ → k) (b : ∀ v, A.D v → k)
    (ha : LC₂ N a) (hb : ∀ v, LC₁ (O v) (b v))
    (h : RawFibre.cob A χ a b = 0) :
    ∃ u, LC₁ N u ∧ s1 χ u = a := by
  let z : cycles χ N := ⟨a,mem_cycles.mpr ⟨ha,congrArg Prod.fst h⟩⟩
  apply (H.cls_zero z).mp
  apply C.inj
  rw [map_zero]
  funext v
  change (K v).cls (pull (A.loc v) (C.cont v) χ z) = 0
  apply ((K v).cls_zero _).mpr
  exact ⟨b v,hb v,(sub_eq_zero.mp (congrFun (congrArg Prod.snd h) v)).symm⟩

include C D in
theorem lift_closed (a : Γ → Γ → k) (b : ∀ v, A.D v → k)
    (ha : LC₂ N a) (hb : ∀ v, LC₁ (O v) (b v))
    (h : RawFibre.cob A χ a b = 0) :
    ∃ (x : Γ → Γ → R) (y : ∀ v, A.D v → R), LC₂ N x ∧ (∀ v, LC₁ (O v) (y v)) ∧
      RawFibre.cob A ω x y = 0 ∧ (∀ g i, θ (x g i) = a g i) ∧
      ∀ v g, θ (y v g) = b v g := by
  obtain ⟨u,hu,du⟩ := C.principal_of_closed a b ha hb h
  let U := D.lift ∘ u
  have hU : LC₁ N U := fun g => (hu g).mono fun _ e => congrArg D.lift e
  have redU : θ ∘ U = u := funext fun _ => D.reduced _
  have l (v : S) : ∃ w : A.D v → R, LC₁ (O v) w ∧ s1 (ω.comp (A.loc v)) w = 0 ∧
      θ ∘ w = b v - u ∘ A.loc v := by
    refine lift_one _ D (C.local_lc v) (C.kummer v) _ ?_ ?_
    · exact (c1 k k (O v)).sub_mem (hb v) (show LC₁ (O v) (u ∘ A.loc v) from
        fun g => (C.cont v g).eventually (hu _))
    · have e : s1 (χ.comp (A.loc v)) (b v) = A.restrict₂ a v :=
        (sub_eq_zero.mp (congrFun (congrArg Prod.snd h) v)).symm
      change FibreSubgroup.coboundary (scalar (χ.comp (A.loc v))) (b v - u ∘ A.loc v) = 0
      rw [map_sub,sub_eq_zero]
      change s1 _ (b v) = s1 _ _
      rw [e,← du]
      funext g i
      simp only [Sites.restrict₂,s1,Function.comp_apply,MonoidHom.comp_apply,map_mul]
  choose w hw dw ew using l
  let y := fun v => w v + U ∘ A.loc v
  refine ⟨s1 ω U,y,(MixedTrace.cob_mem H.mul C.lc _ hU).1,?_,?_,?_,?_⟩
  · exact fun v => (c1 R R (O v)).add_mem (hw v) (show LC₁ (O v) (U ∘ A.loc v) from
      fun g => (C.cont v g).eventually (hU _))
  · refine Prod.ext (show d₂ ω (s1 ω U) = 0 from
      (MixedTrace.cob_mem H.mul C.lc _ hU).2) ?_
    funext v
    apply sub_eq_zero.mpr
    change A.restrict₂ (s1 ω U) v =
      FibreSubgroup.coboundary (scalar (ω.comp (A.loc v))) (w v + U ∘ A.loc v)
    rw [map_add,show FibreSubgroup.coboundary (scalar (ω.comp (A.loc v))) (w v) = 0
      from dw v,zero_add]
    change _ = s1 (ω.comp (A.loc v)) (U ∘ A.loc v)
    funext g i
    simp only [Sites.restrict₂,s1,Function.comp_apply,MonoidHom.comp_apply,map_mul]
  · intro g i
    rw [← red_s1 C.char,redU,du]
  · intro v g
    change θ (w v g + U (A.loc v g)) = _
    rw [map_add,show θ (w v g) = b v g - u (A.loc v g) from congrFun (ew v) g,
      show θ (U (A.loc v g)) = u (A.loc v g) from D.reduced _,sub_add_cancel]

include C D in
theorem divide_boundary (x : A.Top R) (hx : x ∈ B A ω N O) (zero : top A θ x = 0) :
    ∃ y ∈ B A ω N O, x = t • y := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  rw [C.reduce_boundary] at zero
  obtain ⟨u,v,hu,hv,h,eu,ev⟩ := C.lift_closed D _ _ (lc₂_map θ ha)
    (fun w g => (hb w g).mono fun _ e => congrArg θ e) zero
  let c := fun g i => D.divide (a g i - u g i)
  let d := fun w g => D.divide (b w g - v w g)
  have hc : LC₂ N c := lc₂_map D.divide
    (show LC₂ N (a-u) from (c2 R R N).sub_mem ha hu)
  have hd (w : S) : LC₁ (O w) (d w) :=
    fun g => ((hb w g).and (hv w g)).mono fun _ e => congrArg D.divide
      (congrArg₂ (· - ·) e.1 e.2)
  have e : t • (c,d) = (a,b) - (u,v) := by
    refine Prod.ext ?_ ?_
    · funext g i
      exact D.divided _ (by rw [map_sub,eu,sub_self])
    · funext w g
      exact D.divided _ (by rw [map_sub,ev,sub_self])
  refine ⟨_,⟨c,d,hc,hd,rfl⟩,?_⟩
  change boundaryMap A ω (a,b) = t • boundaryMap A ω (c,d)
  rw [← map_smul,e,map_sub,show boundaryMap A ω (u,v) = 0 from h,sub_zero]

end Control
end Selmer.ArithInv

#print axioms Selmer.ArithInv.Control.lift_closed
#print axioms Selmer.ArithInv.Control.divide_boundary
