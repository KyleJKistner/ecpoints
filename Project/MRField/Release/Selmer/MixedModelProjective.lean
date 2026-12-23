import MRField.Release.Selmer.MixedModelFree
import MRField.Release.Selmer.LocalCharts

/-!
# Mixed-characteristic terms of the continuous fibre

The positive ordinary chart, both middle terms and the entire tail
are projective by finite products and the cochain lifting theorem.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.MixedModel
open ContinuousFibre Primitive ResidualRows ContinuousTail Boundary Bar

variable {E V G k : Type*} [CommRing E] [AddCommGroup V] [Module E V] [Field k]
  [Finite E] (ρ : E →+* k) (onto : Function.Surjective ρ) {n : ℕ}
  (nil : RingHom.ker ρ ^ n = ⊥) (N : G → Filter G)

section
variable [Module.Free E V] [Module.Finite E V]
include ρ onto nil

theorem c2_projective : Module.Projective E (c2 E V N) := by
  letI := c1_projective (V := V) ρ onto nil (ProjectiveTables.pairFilter N)
  exact Module.Projective.of_equiv (ProjectiveTables.pairIso N E V)

theorem c3_projective : Module.Projective E (c3 E V N) := by
  letI := c1_projective (V := V) ρ onto nil (ProjectiveTables.tripleFilter N)
  exact Module.Projective.of_equiv (ProjectiveTables.tripleIso N E V)

end

variable [Group G] {N} {L : G →* Module.End E V}

include ρ onto nil in
theorem ordinary_terms (mul : MulCont N) (act : LC₁ N L) (U : Submodule E V)
    (stable : ∀ g w, w ∈ U → L g w ∈ U)
    [Module.Free E U] [Module.Finite E U] :
    (Positive.ordinary mul act U stable).Terms := by
  letI : Module.Projective E (c1 E U N) := c1_projective ρ onto nil N
  letI : Module.Projective E (c2 E U N) := c2_projective ρ onto nil N
  letI : Module.Projective E (c3 E U N) := c3_projective ρ onto nil N
  exact ⟨inferInstanceAs (Module.Projective E U),
    Module.Projective.of_equiv (values1Iso U N),
    Module.Projective.of_equiv (values2Iso U N),
    Module.Projective.of_equiv (values3Iso U N)⟩

section Ordinary
open ContinuousFibre.Chart
variable {W : Type*} [StarRing E] [StarRing k] [AddCommGroup W] [Module k W]
  {L₀ : G →* Module.End k W} {f : Translation.Form E V} {f₀ : Translation.Form k W}
  {χ : G →* E} {χ₀ : G →* k} {p : V →+ W}

def ordinary {n : ℕ}
    (T : Transition p f χ f₀ χ₀ L L₀) (nil : RingHom.ker T.ρ ^ n = ⊥)
    (ker : ∀ x, p x = 0 → x ∈ RingHom.ker T.ρ • (⊤ : Submodule E V))
    (μ : MulCont N) (a : LC₁ N L) (U : Submodule E V)
    [Module.Free E U] [Module.Finite E U]
    (s : ∀ g x, x ∈ U → L g x ∈ U)
    (iso : ∀ x ∈ U, ∀ y ∈ U, f.pair x y = 0)
    (h₀ : ∀ x, (∀ g, L₀ g x - x ∈ T.image U) → x ∈ T.image U)
    (h₂ : ∀ z, LC₂ N z → (∀ g h, z g h ∈ T.image U) → d2 L₀ z = 0 →
      ∃ y, LC₁ N y ∧ (∀ g, y g ∈ T.image U) ∧ d1 L₀ y = z) :
    Chart p (RingHom.ker T.ρ) f χ f₀ χ₀ (Positive.ordinary μ a U s) (T.ordinary μ a U s) where
  terms := ordinary_terms T.ρ T.surj nil μ a U s
  good := Positive.ordinary_good μ a U s f χ iso
  good₀ := Positive.ordinary_good μ (T.action a) (T.image U) (T.stable U s) f₀ χ₀ (T.iso U iso)
  positive := letI := RingHom.ker_isMaximal_of_surjective T.ρ T.surj
    PositiveTerms.ordinary nil ker μ a (T.action a) U (T.image U) s
    (T.stable U s) (T.red U) (T.onto_image U)
  low := LowTerms.ordinary μ a (T.action a) U (T.image U) s (T.stable U s)
    (T.red U) (T.onto_image U)
  erase z hz closed := by
    change z ∈ values2 (T.image U) N at hz
    obtain ⟨y,hy,hu,e⟩ := h₂ z hz.1 hz.2 closed
    exact ⟨y,⟨hy,hu⟩,e⟩
  compare := LocalComparison.ordinary μ (T.action a) (T.image U) (T.stable U s) h₀
  U := U
  U₀ := T.image U
  free := inferInstance
  finite := inferInstance
  stable := s
  stable₀ := T.stable U s
  degree2 := rfl
  degree3 := rfl
  degree2₀ := rfl
  degree3₀ := rfl
  red := T.red U
  onto := T.onto_image U

end Ordinary

variable {S : Type*} [Fintype S] {A : Sites G S} {O : ∀ v, A.D v → Filter (A.D v)}
  [Module.Free E V] [Module.Finite E V]
  (F : Diagram A L N O) (pos : ∀ v, (F.pos v).Terms)

attribute [local instance] ProjectiveTables.prod ProjectiveTables.pi

include ρ onto nil

include pos in
theorem projective_X : Module.Projective E F.X := by
  letI : ∀ v, Module.Projective E (F.pos v).u1 := fun v => (pos v).p1
  letI : Module.Projective E (S → V) := ProjectiveTables.pi_module (fun _ : S => V)
  letI : Module.Projective E (⊤ : Submodule E (S → V)) :=
    Module.Projective.of_equiv Submodule.topEquiv.symm
  letI : Module.Projective E (c1 E V N) := c1_projective ρ onto nil N
  unfold Diagram.X
  infer_instance

include pos in
theorem projective_Y : Module.Projective E F.Y := by
  letI : ∀ v, Module.Projective E (F.pos v).u2 := fun v => (pos v).p2
  letI : ∀ v, Module.Projective E (c1 E V (O v)) := fun v =>
    c1_projective ρ onto nil (O v)
  letI : Module.Projective E (c2 E V N) := c2_projective ρ onto nil N
  unfold Diagram.Y
  infer_instance

theorem projective_tail (T : Extension F)
    [∀ v, Module.Free E (T.U v)] [∀ v, Module.Finite E (T.U v)] (i : ℕ) :
    Module.Projective E (T.C i) := by
  letI : Module.Projective E (Co E V N (i+3)) := c1_projective ρ onto nil _
  letI : ∀ v, Module.Projective E (Co E V (O v) (i+2)) := fun _ =>
    c1_projective ρ onto nil _
  letI : ∀ v, Module.Projective E (Pos (T.U v) (O v) (i+3)) := fun v => by
    letI : Module.Projective E (Co E (T.U v) (O v) (i+3)) := c1_projective ρ onto nil _
    exact Module.Projective.of_equiv (values1Iso (T.U v) (argFilter (O v) (i+3)))
  letI : Module.Projective E (∀ v, Pos (T.U v) (O v) (i+3)) :=
    ProjectiveTables.pi_module _
  letI : Module.Projective E (∀ v, Co E V (O v) (i+2)) := ProjectiveTables.pi_module _
  unfold Extension.C
  infer_instance

end Selmer.MixedModel

#print axioms Selmer.MixedModel.ordinary
#print axioms Selmer.MixedModel.projective_X
#print axioms Selmer.MixedModel.projective_Y
#print axioms Selmer.MixedModel.projective_tail
