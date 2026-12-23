import MRField.Release.Selmer.RowsDiagram

/-!
# Local maximality from a dimension calculation

Take independent positive cycles in ordinary local H¹ and at most as
many parameters for classes modulo the positive image. Local duality and
the bar Leibniz rule then give the annihilator bound.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ResidualRows

open Filter Primitive Bar Boundary RawFibre Subcomplex ContinuousFibre

variable {k V Γ S : Type*} [Field k] [AddCommGroup V] [Module k V] [Group Γ]
  (A : Sites Γ S) (L : Γ →* Module.End k V)
  (M : ∀ v, A.D v → Filter (A.D v)) (U : Submodule k (AtOne A V))

/-- Coordinates certify independence modulo boundaries. The last fields
give a covering of H¹ modulo positive classes by equally many parameters.
For example, take any complement and choose linear representatives. -/
structure Half (ι : Type*) where
  b : ι → AtOne A V
  mem : ∀ i, b i ∈ U
  closed : ∀ i, ld A L (b i) = 0
  coord : ι → AtOne A V →ₗ[k] k
  exact : ∀ i w, coord i (bd A L w) = 0
  diag : ∀ i, coord i (b i) = 1
  off : ∀ i j, i ≠ j → coord i (b j) = 0
  r : (ι → k) → AtOne A V
  zero : r 0 = 0
  cover : ∀ a, Cycle A L M a → ∃ u b, b ∈ U ∧ ld A L b = 0 ∧
    ∃ w, a = b + bd A L w + r u

variable {A L M U} {ι : Type*}

theorem Half.prescribe [Fintype ι] (C : Half A L M U ι) (q : ι → k) :
    ∃ ℓ : AtOne A V →ₗ[k] k, (∀ w, ℓ (bd A L w) = 0) ∧ ∀ i, ℓ (C.b i) = q i := by
  classical
  refine ⟨∑ i, q i • C.coord i, ?_, ?_⟩
  · intro w
    simp [LinearMap.sum_apply,C.exact]
  · intro i
    rw [LinearMap.sum_apply, Finset.sum_eq_single i]
    · simp [C.diag]
    · intro j _ h
      simp [C.off j i h]
    · simp


variable [StarRing k] {f : Translation.Form k V} {tr : A.Top k →ₗ[k] k}
  {χ : Γ →* k} {N : Γ → Filter Γ}
  (kill : Descends A χ tr N M)
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)

private theorem tate_add (a b h : AtOne A V) :
    tate A L f tr (a + b) h = tate A L f tr a h + tate A L f tr b h := by
  unfold tate
  rw [← map_add]
  apply congrArg tr
  apply Prod.ext
  · simp
  · funext v g j
    simp only [cup11, Prod.snd_add, Pi.add_apply, f.add]

include kill sim in
theorem tate_boundary (w : S → V) {h : AtOne A V} (ch : Cycle A L M h) :
    tate A L f tr (bd A L w) h = 0 := by
  let x := fun v => cup01 f (L.comp (A.loc v)) (w v) (h v)
  have hx : ∀ v, LC₁ (M v) (x v) := by
    intro v g
    exact (ch.1 v g).mono (fun _ e => congrArg (f.pair (w v)) e)
  have dx (v : S) : s1 (χ.comp (A.loc v)) (x v) =
      cup11 f (L.comp (A.loc v)) (bd A L w v) (h v) := by
    have cv : d1 (L.comp (A.loc v)) (h v) = 0 := congrFun ch.2 v
    unfold x
    rw [leibniz01 _ _ _ (fun g => sim (A.loc v g)), cv]
    funext g j
    simp [cup02, bd]
  have hz : LC₂ N (0 : Γ → Γ → k) := fun _ _ =>
    ⟨Set.univ, univ_mem, Set.univ, univ_mem, fun _ _ _ _ => rfl⟩
  have eq : cob A χ 0 x = -((0, fun v =>
      cup11 f (L.comp (A.loc v)) (bd A L w v) (h v)) : A.Top k) := by
    apply Prod.ext
    · funext g j l; simp [cob,s2,Boundary.d₂]
    · funext v g j; simp [cob,Sites.restrict₂,dx]
  have hkill := kill 0 x hz hx
  rw [eq,map_neg,neg_eq_zero] at hkill
  exact hkill


variable {X : Submodule k (One A V)} {Y : Submodule k (Two A V)}
  {B : Submodule k (V × (S → V))}
  (cont : Admissible A L X Y B f χ N M)
  (shape : Shape A L X Y N U)
  (tateDual : LocalDuality A L M f tr)
  [Finite k] [Fintype ι] (C : Half A L M U ι)

include kill sim cont shape tateDual C in
/-- Local maximality follows from independent positive classes, the
dimension bound on the quotient and ordinary Tate surjectivity. -/
theorem maximal_of_half : Maximal A L M U f tr := by
  classical
  let lift (a : AtOne A V) (ha : a ∈ U) : X :=
    ⟨(0,a,0),shape.lift 0 (fun _ => Eventually.of_forall fun _ => rfl) a ha 0⟩
  have cycle (i : ι) : Cycle A L M (C.b i) :=
    ⟨cont.plus (lift _ (C.mem i)), C.closed i⟩
  let T : (ι → k) → ι → k := fun u i => tate A L f tr (C.r u) (C.b i)
  have formula (u) (b : AtOne A V) (hb : b ∈ U) (w : S → V) (i : ι) :
      tate A L f tr (b + bd A L w + C.r u) (C.b i) = T u i := by
    have h₁ : tate A L f tr b (C.b i) = 0 :=
      cont.iso kill (lift _ hb) (lift _ (C.mem i))
    rw [tate_add, tate_add, h₁, tate_boundary kill sim w (cycle i),zero_add,zero_add]

  have onto : Function.Surjective T := by
    intro q
    obtain ⟨ℓ,hℓ,e⟩ := C.prescribe q
    obtain ⟨a,ha,pairing⟩ := tateDual ℓ hℓ
    obtain ⟨u,b,hb,_,w,hu⟩ := C.cover a ha
    refine ⟨u,funext fun i => ?_⟩
    rw [← formula u b hb w, ← hu,pairing _ (cycle i),e]
  have injective : Function.Injective T := Finite.injective_iff_surjective.mpr onto
  intro a ha orth
  obtain ⟨u,b,hb,db,w,hu⟩ := C.cover a ha
  have eq : u = 0 := by
    apply injective
    funext i
    rw [← formula u b hb w, ← hu, orth _ (C.mem i) (C.closed i)]
    have hzero : tate A L f tr 0 (C.b i) = 0 :=
      cont.iso kill (lift _ U.zero_mem) (lift _ (C.mem i))
    unfold T
    rw [C.zero,hzero]
  refine ⟨b,hb,db,w,?_⟩
  rw [hu,eq,C.zero,add_zero]


include kill sim tateDual in
theorem diagram_maximal (G : Diagram A L N M)
    (good : ∀ v, (G.pos v).Good f (χ.comp (A.loc v)))
    (vanish : ∀ v, Erase (G.pos v)) (frame : Half A L M (plus G) ι) :
    Maximal A L M (plus G) f tr :=
  maximal_of_half kill sim (G.admissible _ _ good) (diagram_shape G vanish) tateDual frame

end Selmer.ResidualRows

#print axioms Selmer.ResidualRows.diagram_maximal
