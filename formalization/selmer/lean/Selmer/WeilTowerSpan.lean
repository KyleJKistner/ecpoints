import Selmer.ConstantPositive

/-!
# Ordinary positive cochains under constant extension

A locally constant cochain with finite target splits as a finite sum over
its fibres. On each fibre one can extend the coefficients separately.
This identifies the constant spans with the *full* ordinary subcomplex
even for an infinite local Galois group.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.WeilTower
open Primitive Bar ContinuousFibre ConstantPositive Classical

variable {R B V W G : Type*} [CommRing R] [CommRing B]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module B W]
  (i : V →+ W) (U : Submodule R V)

theorem mem_extend (x : V) (hx : x ∈ U) : i x ∈ extend B i U :=
  Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩

variable [Finite W]

private theorem tables {D M : Type*} [AddCommGroup M] [Module B M]
    (a : Submodule B M) (ev : M →ₗ[B] D → W) (inj : Function.Injective ev)
    (c : M) (point : ∀ d, ev c d ∈ extend B i U)
    (test : ∀ w, ∀ x ∈ U, ∃ y ∈ a, ∀ d, ev y d = if ev c d = w then i x else 0) :
    c ∈ a := by
  let Z := Set.range (ev c)
  letI := Fintype.ofFinite Z
  let b (w : W) (y : W) : D → W := fun d => if ev c d = w then y else 0
  have hit (w y : W) (hy : y ∈ extend B i U) : b w y ∈ a.map ev := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x,rfl⟩ := hy
      obtain ⟨z,hz,e⟩ := test w x.val x.property
      exact ⟨z,hz,funext e⟩
    | zero =>
      rw [show b w 0 = 0 by ext; simp [b]]
      exact Submodule.zero_mem _
    | add u v _ _ hu hv =>
      rw [show b w (u + v) = b w u + b w v by
        ext d; by_cases h : ev c d = w <;> simp [b,h]]
      exact Submodule.add_mem _ hu hv
    | smul r u _ hu =>
      rw [show b w (r • u) = r • b w u by
        ext d; by_cases h : ev c d = w <;> simp [b,h]]
      exact Submodule.smul_mem _ r hu
  have eq : ev c = ∑ w : Z, b w.val w.val := by
    funext d
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem
      (⟨ev c d,d,rfl⟩ : Z) (Finset.mem_univ _)]
    · simp [b]
    · exact fun w _ h => if_neg (fun e => h (Subtype.ext e.symm))
  have hc : ev c ∈ a.map ev := by
    rw [eq]
    apply Submodule.sum_mem
    rintro ⟨w,d,rfl⟩ _
    exact hit _ _ (point d)
  obtain ⟨z,hz,h⟩ := hc
  exact inj h ▸ hz

variable (B) {N : G → Filter G}

theorem extend_one :
    extend B (i.compLeft G) (values1 U N) = values1 (extend B i U) N := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨fun g => (x.property.1 g).mono fun _ e => congrArg i e,
      fun g => mem_extend i U _ (x.property.2 g)⟩
  intro c hc
  refine tables i U _ LinearMap.id Function.injective_id c hc.2 ?_
  intro w x hx
  let y : G → V := fun g => if c g = w then x else 0
  have hy : y ∈ values1 U N := by
    refine ⟨fun g => (hc.1 g).mono fun h e => ?_,fun g => ?_⟩
    · simp only [y,e]
    · unfold y; split <;> first | exact hx | exact U.zero_mem
  refine ⟨_,Submodule.subset_span ⟨⟨y,hy⟩,rfl⟩,fun g => ?_⟩
  change i (y g) = if c g = w then i x else 0
  by_cases h : c g = w <;> simp [y,h]

theorem extend_two :
    extend B ((i.compLeft G).compLeft G) (values2 U N) = values2 (extend B i U) N := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    refine ⟨fun g h => ?_,fun g h => mem_extend i U _ (x.property.2 g h)⟩
    obtain ⟨S,hS,T,hT,e⟩ := x.property.1 g h
    exact ⟨S,hS,T,hT,fun a ha b hb => congrArg i (e a ha b hb)⟩
  intro c hc
  let ev : (G → G → W) →ₗ[B] G × G → W :=
    { toFun := fun z d => z d.1 d.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine tables i U _ ev (fun _ _ e => funext fun g => funext fun h => congrFun e (g,h))
    c (fun d => hc.2 d.1 d.2) ?_
  intro w x hx
  let y : G → G → V := fun g h => if c g h = w then x else 0
  have hy : y ∈ values2 U N := by
    refine ⟨fun g h => ?_,fun g h => ?_⟩
    · obtain ⟨S,hS,T,hT,e⟩ := hc.1 g h
      exact ⟨S,hS,T,hT,fun a ha b hb => by simp only [y,e a ha b hb]⟩
    · unfold y; split <;> first | exact hx | exact U.zero_mem
  refine ⟨_,Submodule.subset_span ⟨⟨y,hy⟩,rfl⟩,fun d => ?_⟩
  change i (y d.1 d.2) = if c d.1 d.2 = w then i x else 0
  by_cases h : c d.1 d.2 = w <;> simp [y,h]

theorem extend_three :
    extend B (((i.compLeft G).compLeft G).compLeft G) (values3 U N) =
      values3 (extend B i U) N := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    refine ⟨fun g h l => ?_,fun g h l => mem_extend i U _ (x.property.2 g h l)⟩
    obtain ⟨S,hS,T,hT,A,hA,e⟩ := x.property.1 g h l
    exact ⟨S,hS,T,hT,A,hA,fun a ha b hb d hd => congrArg i (e a ha b hb d hd)⟩
  intro c hc
  let ev : (G → G → G → W) →ₗ[B] G × G × G → W :=
    { toFun := fun z d => z d.1 d.2.1 d.2.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine tables i U _ ev (fun _ _ e => funext fun g => funext fun h =>
    funext fun l => congrFun e (g,h,l)) c (fun d => hc.2 d.1 d.2.1 d.2.2) ?_
  intro w x hx
  let y : G → G → G → V := fun g h l => if c g h l = w then x else 0
  have hy : y ∈ values3 U N := by
    refine ⟨fun g h l => ?_,fun g h l => ?_⟩
    · obtain ⟨S,hS,T,hT,A,hA,e⟩ := hc.1 g h l
      exact ⟨S,hS,T,hT,A,hA,fun a ha b hb d hd => by simp only [y,e a ha b hb d hd]⟩
    · unfold y; split <;> first | exact hx | exact U.zero_mem
  refine ⟨_,Submodule.subset_span ⟨⟨y,hy⟩,rfl⟩,fun d => ?_⟩
  change i (y d.1 d.2.1 d.2.2) = if c d.1 d.2.1 d.2.2 = w then i x else 0
  by_cases h : c d.1 d.2.1 d.2.2 = w <;> simp [y,h]

variable {B} [Group G] {L : G →* Module.End R V} {H : G →* Module.End B W}
  (act : ∀ g x, i (L g x) = H g (i x)) (s : ∀ g x, x ∈ U → L g x ∈ U)

omit [Finite W] in
include act s in
theorem extend_stable (g : G) (x : W) (hx : x ∈ extend B i U) :
    H g x ∈ extend B i U := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x,rfl⟩ := hy
    dsimp only
    rw [← act]
    exact mem_extend i U _ (s g _ x.property)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ r hy

theorem extend_ordinary (mul : MulCont N) (a : LC₁ N L) (b : LC₁ N H) :
    ConstantPositive.positive i (Positive.ordinary mul a U s) (Or.inl act) =
      Positive.ordinary mul b (extend B i U) (extend_stable i U act s) := by
  simp only [ConstantPositive.positive,Positive.ordinary,extend_one,extend_two,extend_three]

end Selmer.WeilTower

#print axioms Selmer.WeilTower.extend_ordinary

