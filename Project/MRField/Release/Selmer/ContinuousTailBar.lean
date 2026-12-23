import MRField.Release.Selmer.ContinuousFibreProjective

/-!
# The inhomogeneous continuous bar differential in arbitrary degree

Arguments are nested pairs ending in an empty tuple. The operator
internal to the differential is the alternating sum obtained by
multiplying adjacent arguments or omitting the final one. Its
composition identity proves cancellation in every degree.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ContinuousTail
open Filter Primitive ContinuousFibre

variable {E V G H : Type*} [CommRing E] [AddCommGroup V] [Module E V]
  [Group G] [Group H]

universe u

def Args (G : Type u) : ℕ → Type u
  | 0 => PUnit
  | n+1 => G × Args G n

def internal : ∀ n, (Args G n → V) → G → Args G n → V
  | 0, f, _, t => f t
  | n+1, f, g, t => f (g * t.1,t.2) - internal n (fun u => f (g,u)) t.1 t.2

theorem internal_add (n : ℕ) (f q : Args G n → V) (g : G) :
    internal n (f + q) g = internal n f g + internal n q g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    funext t
    change f (g*t.1,t.2) + q (g*t.1,t.2) - internal n
      ((fun a => f (g,a)) + (fun a => q (g,a))) t.1 t.2 = _
    rw [ih]
    simp only [internal,Pi.add_apply]
    abel

theorem internal_sub (n : ℕ) (f q : Args G n → V) (g : G) :
    internal n (f - q) g = internal n f g - internal n q g :=
  eq_sub_iff_add_eq.mpr (by rw [← internal_add,sub_add_cancel])

theorem internal_smul (n : ℕ) (r : E) (f : Args G n → V) (g : G) :
    internal n (r • f) g = r • internal n f g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    funext t
    change r • f (g*t.1,t.2) - internal n (r • (fun a => f (g,a))) t.1 t.2 = _
    rw [ih]
    simp only [internal,Pi.smul_apply,smul_sub]

theorem internal_map (n : ℕ) (B : V →ₗ[E] V) (f : Args G n → V) (g : G) :
    internal n (B ∘ f) g = B ∘ internal n f g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    funext t
    change B (f (g*t.1,t.2)) - internal n (B ∘ (fun a => f (g,a))) t.1 t.2 = _
    rw [ih]
    simp only [internal,Function.comp_apply,map_sub]

theorem internal_mul (n : ℕ) (f : Args G n → V) (g h : G) :
    internal n (internal n f g) h = internal n f (g*h) := by
  induction n generalizing g h with
  | zero => rfl
  | succ n ih =>
    funext t
    change f (g*(h*t.1),t.2) - internal n (fun a => f (g,a)) (h*t.1) t.2 -
      internal n ((fun a => f (g*h,a)) - internal n (fun a => f (g,a)) h) t.1 t.2 = _
    rw [internal_sub,ih]
    simp only [internal,Pi.sub_apply,mul_assoc]
    abel

variable (L : G →* Module.End E V)

/-- The inhomogeneous differential on all tables, before continuity. -/
def bar (n : ℕ) (f : Args G n → V) (t : Args G (n+1)) : V :=
  L t.1 (f t.2) - internal n f t.1 t.2

theorem bar_bar (n : ℕ) (f : Args G n → V) : bar L (n+1) (bar L n f) = 0 := by
  funext t
  let g := t.1
  let h := t.2.1
  let a := t.2.2
  change L g (L h (f a) - internal n f h a) -
    (L (g*h) (f a) - internal n f (g*h) a -
      internal n ((L g) ∘ f - internal n f g) h a) = (0 : V)
  rw [internal_sub,internal_map,internal_mul]
  simp only [map_sub,map_mul,Module.End.mul_apply,Pi.sub_apply,Function.comp_apply]
  abel

theorem bar_add (n : ℕ) (f q : Args G n → V) :
    bar L n (f+q) = bar L n f + bar L n q := by
  funext t
  simp only [bar,internal_add,Pi.add_apply,map_add]
  abel

theorem bar_smul (n : ℕ) (r : E) (f : Args G n → V) :
    bar L n (r • f) = r • bar L n f := by
  funext t
  simp only [bar,internal_smul,Pi.smul_apply,map_smul,smul_sub]

def argFilter (N : G → Filter G) : ∀ n, Args G n → Filter (Args G n)
  | 0, t => pure t
  | n+1, t => N t.1 ×ˢ argFilter N n t.2

section Filters
variable {α β γ : Type*} {P : Filter α} {Q : Filter β} {U : Filter γ}

theorem rectangle {S : Set (α × β)} :
    S ∈ P ×ˢ Q ↔ ∃ A ∈ P, ∃ B ∈ Q, ∀ a ∈ A, ∀ b ∈ B, (a,b) ∈ S := by
  constructor
  · rintro ⟨A, ⟨C,hC,hA⟩, B, ⟨D,hD,hB⟩, rfl⟩
    exact ⟨C,hC,D,hD,fun g hg h hh =>
      ⟨hA (show (g,h) ∈ Prod.fst ⁻¹' C from hg),hB (show (g,h) ∈ Prod.snd ⁻¹' D from hh)⟩⟩
  · rintro ⟨A,hA,B,hB,f⟩
    exact mem_inf_of_inter (preimage_mem_comap hA) (preimage_mem_comap hB)
      fun ⟨g,h⟩ e => f g e.1 h e.2

theorem first : Tendsto Prod.fst (P ×ˢ Q) P :=
  tendsto_def.mpr fun s hs => rectangle.mpr ⟨s,hs,Set.univ,univ_mem,fun _ h _ _ => h⟩

theorem last : Tendsto Prod.snd (P ×ˢ Q) Q :=
  tendsto_def.mpr fun s hs => rectangle.mpr ⟨Set.univ,univ_mem,s,hs,fun _ _ _ h => h⟩

theorem both {f : γ → α} {g : γ → β} (hf : Tendsto f U P) (hg : Tendsto g U Q) :
    Tendsto (fun x => (f x,g x)) U (P ×ˢ Q) := by
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨A,hA,B,hB,t⟩ := rectangle.mp hs
  exact mem_of_superset (inter_mem (hf hA) (hg hB)) fun _ h => t _ h.1 _ h.2

end Filters

variable {α : Type*} {P : Filter α} {N : G → Filter G}

theorem tendsto_mul (mul : MulCont N) {x y : α → G} {g h : G}
    (hx : Tendsto x P (N g)) (hy : Tendsto y P (N h)) :
    Tendsto (fun i => x i * y i) P (N (g*h)) := by
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨A,hA,B,hB,t⟩ := mul g h s hs
  exact mem_of_superset (inter_mem (hx hA) (hy hB)) fun _ h => t _ h.1 _ h.2

/-- Continuity of the internal faces, allowing source cochains to vary
with the parameter from the original neighbourhood. -/
theorem internal_lc (mul : MulCont N) (n : ℕ)
    (f : α → Args G n → V) (f₀ : Args G n → V)
    (hf : ∀ (u : α → Args G n) a, Tendsto u P (argFilter N n a) →
      ∀ᶠ i in P, f i (u i) = f₀ a)
    (x : α → G) (g : G) (hx : Tendsto x P (N g))
    (u : α → Args G n) (a : Args G n) (hu : Tendsto u P (argFilter N n a)) :
    ∀ᶠ i in P, internal n (f i) (x i) (u i) = internal n f₀ g a := by
  induction n generalizing x g with
  | zero => exact hf u a hu
  | succ n ih =>
    have h₁ : Tendsto (fun i => (u i).1) P (N a.1) := first.comp hu
    have h₂ : Tendsto (fun i => (u i).2) P (argFilter N n a.2) := last.comp hu
    have q := hf (fun i => (x i * (u i).1,(u i).2)) (g*a.1,a.2)
      (both (tendsto_mul mul hx h₁) h₂)
    have r := ih (fun i v => f i (x i,v)) (fun v => f₀ (g,v))
      (fun v v₀ hv => hf (fun i => (x i,v i)) (g,v₀) (both hx hv))
      _ _ h₁ _ _ h₂
    exact (q.and r).mono fun _ h => congrArg₂ (· - ·) h.1 h.2

theorem bar_lc (mul : MulCont N) (act : LC₁ N L) (n : ℕ)
    (f : Args G n → V) (hf : LC₁ (argFilter N n) f) :
    LC₁ (argFilter N (n+1)) (bar L n f) := by
  intro t
  have h₁ : Tendsto Prod.fst (argFilter N (n+1) t) (N t.1) := first
  have h₂ : Tendsto Prod.snd (argFilter N (n+1) t) (argFilter N n t.2) := last
  have r := internal_lc mul n (fun _ => f) f
    (fun _ a h => h.eventually (hf a)) _ _ h₁ _ _ h₂
  exact ((h₁.eventually (act t.1)).and ((h₂.eventually (hf t.2)).and r)).mono fun _ h =>
    congrArg₂ (· - ·) (congrArg₂ (fun (a : Module.End E V) b => a b) h.1 h.2.1) h.2.2

/-- The module of continuous inhomogeneous cochains in degree n. -/
abbrev Co (E V : Type*) [CommRing E] [AddCommGroup V] [Module E V]
    (N : G → Filter G) (n : ℕ) := ↥(c1 E V (argFilter N n))

def d (mul : MulCont N) (act : LC₁ N L) (n : ℕ) : Co E V N n →ₗ[E] Co E V N (n+1) where
  toFun x := ⟨bar L n x.val,bar_lc L mul act n x.val x.property⟩
  map_add' x y := Subtype.ext (bar_add L n x.val y.val)
  map_smul' r x := Subtype.ext (bar_smul L n r x.val)

theorem d_d (mul : MulCont N) (act : LC₁ N L) (n : ℕ) (x : Co E V N n) :
    d L mul act (n+1) (d L mul act n x) = 0 :=
  Subtype.ext (bar_bar L n x.val)

omit [Group G] in
theorem projective (k : Type*) [Field k] [Algebra k E] [FiniteDimensional k E]
    [Module.Free E V] [Module.Finite E V] (N : G → Filter G) (n : ℕ) :
    Module.Projective E (Co E V N n) :=
  ProjectiveTables.c1_projective k _


section Pullback

variable (r : H →* G) {O : H → Filter H}

def reindex : ∀ n, Args H n → Args G n
  | 0, _ => PUnit.unit
  | n+1, t => (r t.1,reindex n t.2)

theorem reindex_lc (hr : ∀ x, Tendsto r (O x) (N (r x))) (n : ℕ) (t : Args H n) :
    Tendsto (reindex r n) (argFilter O n t) (argFilter N n (reindex r n t)) := by
  induction n with
  | zero => exact tendsto_pure.mpr (Eventually.of_forall fun _ => rfl)
  | succ n ih => exact both ((hr t.1).comp first) ((ih t.2).comp last)

theorem internal_reindex (n : ℕ) (f : Args G n → V) (g : H) (t : Args H n) :
    internal n (f ∘ reindex r n) g t = internal n f (r g) (reindex r n t) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    change f (r (g*t.1),reindex r n t.2) -
      internal n ((fun a => f (r g,a)) ∘ reindex r n) t.1 t.2 = _
    rw [ih,map_mul]
    rfl

def pull (hr : ∀ x, Tendsto r (O x) (N (r x))) (n : ℕ) :
    Co E V N n →ₗ[E] Co E V O n where
  toFun x := ⟨x.val ∘ reindex r n,fun t =>
    (reindex_lc r hr n t).eventually (x.property (reindex r n t))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_d (hr : ∀ x, Tendsto r (O x) (N (r x))) (m : MulCont N) (w : MulCont O)
    (a : LC₁ N L) (b : LC₁ O (L.comp r)) (n : ℕ) (x : Co E V N n) :
    pull r hr (n+1) (d L m a n x) = d (L.comp r) w b n (pull r hr n x) := by
  apply Subtype.ext
  funext t
  exact congrArg (L (r t.1) (x.val (reindex r n t.2)) - ·)
    (internal_reindex r n x.val t.1 t.2).symm

end Pullback

section Positive

variable (U : Submodule E V)

abbrev Pos (U : Submodule E V) (N : G → Filter G) (n : ℕ) :=
  ↥(values1 U (argFilter N n))

def incl (N : G → Filter G) (n : ℕ) : Pos U N n →ₗ[E] Co E V N n where
  toFun x := ⟨x.val,x.property.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem internal_mem (n : ℕ) (f : Args G n → V) (hf : ∀ t, f t ∈ U) (g : G) (a : Args G n) :
    internal n f g a ∈ U := by
  induction n generalizing g with
  | zero => exact hf a
  | succ n ih =>
    exact U.sub_mem (hf (g*a.1,a.2))
      (ih (fun t => f (g,t)) (fun t => hf (g,t)) _ _)

def posD (mul : MulCont N) (act : LC₁ N L) (stable : ∀ g x, x ∈ U → L g x ∈ U) (n : ℕ) :
    Pos U N n →ₗ[E] Pos U N (n+1) where
  toFun x := ⟨bar L n x.val,bar_lc L mul act n x.val x.property.1,fun t =>
    U.sub_mem (stable t.1 _ (x.property.2 t.2)) (internal_mem U n _ x.property.2 _ _)⟩
  map_add' x y := Subtype.ext (bar_add L n x.val y.val)
  map_smul' r x := Subtype.ext (bar_smul L n r x.val)

theorem incl_d (mul : MulCont N) (act : LC₁ N L) (stable : ∀ g x, x ∈ U → L g x ∈ U)
    (n : ℕ) (x : Pos U N n) :
    incl U N (n+1) (posD L U mul act stable n x) = d L mul act n (incl U N n x) := rfl

theorem posD_posD (mul : MulCont N) (act : LC₁ N L) (stable : ∀ g x, x ∈ U → L g x ∈ U)
    (n : ℕ) (x : Pos U N n) :
    posD L U mul act stable (n+1) (posD L U mul act stable n x) = 0 :=
  Subtype.ext (bar_bar L n x.val)

omit [Group G] in
theorem pos_projective (k : Type*) [Field k] [Algebra k E] [FiniteDimensional k E]
    [Module.Free E U] [Module.Finite E U] (N : G → Filter G) (n : ℕ) :
    Module.Projective E (Pos U N n) := by
  letI : Module.Projective E (Co E U N n) := projective k N n
  exact Module.Projective.of_equiv (values1Iso U (argFilter N n))

end Positive
end Selmer.ContinuousTail

#print axioms Selmer.ContinuousTail.d_d
#print axioms Selmer.ContinuousTail.bar_lc
#print axioms Selmer.ContinuousTail.pull_d
#print axioms Selmer.ContinuousTail.posD_posD
#print axioms Selmer.ContinuousTail.pos_projective
