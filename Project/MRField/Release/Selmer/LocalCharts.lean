import MRField.Release.Selmer.ProjectiveTablesLow
import MRField.Release.Selmer.ProjectiveTablesBasis
import MRField.Release.Selmer.RowsGlobal
import MRField.Release.Selmer.ContinuousTailExtension

/-!
# Compatible local charts

A local chart records the coefficient submodules continuing the two
positive complexes in degrees at least two. Its comparison statements
refer to the actual submodules of cochains. The constructions below
derive the residual line and its action from the integral line.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ContinuousFibre
open Primitive Bar Boundary ResidualRows ContinuousTail

variable {E k V W G : Type*} [CommRing E] [Field k] [StarRing E] [StarRing k]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module k W] [Group G]
  {N : G → Filter G} {L : G →* Module.End E V} {L₀ : G →* Module.End k W}
  {f : Translation.Form E V} {f₀ : Translation.Form k W}
  {χ : G →* E} {χ₀ : G →* k} {p : V →+ W} {I : Ideal E}

structure Chart (p : V →+ W) (I : Ideal E) (f : Translation.Form E V)
    (χ : G →* E) (f₀ : Translation.Form k W) (χ₀ : G →* k)
    (P : Positive L N) (Q : Positive L₀ N) where
  terms : P.Terms
  good : P.Good f χ
  good₀ : Q.Good f₀ χ₀
  positive : PositiveTerms p I P Q
  low : LowTerms p P Q
  erase : Erase Q
  compare : LocalComparison Q
  U : Submodule E V
  U₀ : Submodule k W
  free : Module.Free E U
  finite : Module.Finite E U
  stable : ∀ g x, x ∈ U → L g x ∈ U
  stable₀ : ∀ g x, x ∈ U₀ → L₀ g x ∈ U₀
  degree2 : P.u2 = values2 U N
  degree3 : P.u3 = values3 U N
  degree2₀ : Q.u2 = values2 U₀ N
  degree3₀ : Q.u3 = values3 U₀ N
  red : ∀ x ∈ U, p x ∈ U₀
  onto : ∀ y ∈ U₀, ∃ x ∈ U, p x = y

namespace Chart

/-- The local coefficient identities before any positive choices. -/
structure Transition (p : V →+ W) (f : Translation.Form E V) (χ : G →* E)
    (f₀ : Translation.Form k W) (χ₀ : G →* k)
    (L : G →* Module.End E V) (L₀ : G →* Module.End k W) where
  ρ : E →+* k
  surj : Function.Surjective ρ
  onto : Function.Surjective p
  smul : ∀ a x, p (a • x) = ρ a • p x
  act : ∀ g x, p (L g x) = L₀ g (p x)
  pair : ∀ x y, ρ (f.pair x y) = f₀.pair (p x) (p y)
  char : ∀ g, ρ (χ g) = χ₀ g

namespace Transition
variable (T : Transition p f χ f₀ χ₀ L L₀)

include T in
theorem action (act : LC₁ N L) : LC₁ N L₀ := by
  intro g
  apply (act g).mono
  intro h e
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := T.onto x
  rw [← T.act, ← T.act, e]

def image (U : Submodule E V) : Submodule k W where
  carrier := {y | ∃ x ∈ U, p x = y}
  zero_mem' := ⟨0,U.zero_mem,map_zero p⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,U.add_mem hx hy,map_add p x y⟩
  smul_mem' := by
    rintro a _ ⟨x,hx,rfl⟩
    obtain ⟨r,rfl⟩ := T.surj a
    exact ⟨r • x,U.smul_mem r hx,T.smul r x⟩

theorem red (U : Submodule E V) (x : V) (hx : x ∈ U) : p x ∈ T.image U :=
  ⟨x,hx,rfl⟩

theorem onto_image (U : Submodule E V) (y : W) (hy : y ∈ T.image U) :
    ∃ x ∈ U, p x = y := hy

theorem stable (U : Submodule E V) (s : ∀ g x, x ∈ U → L g x ∈ U) :
    ∀ g x, x ∈ T.image U → L₀ g x ∈ T.image U := by
  rintro g _ ⟨x,hx,rfl⟩
  exact ⟨L g x,s g x hx,T.act g x⟩

theorem iso (U : Submodule E V) (h : ∀ x ∈ U, ∀ y ∈ U, f.pair x y = 0) :
    ∀ x ∈ T.image U, ∀ y ∈ T.image U, f₀.pair x y = 0 := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [← T.pair,h x hx y hy,map_zero]

def ordinary (μ : MulCont N) (a : LC₁ N L) (U : Submodule E V)
    (s : ∀ g x, x ∈ U → L g x ∈ U) : Positive L₀ N :=
  Positive.ordinary μ (T.action a) (T.image U) (T.stable U s)

end Transition

/-- The local residual quotient has no invariants, and degree two
continuous cohomology on the residual line vanishes. -/
def ordinary [Finite E] [Algebra k E] [I.IsMaximal] {n : ℕ}
    (T : Transition p f χ f₀ χ₀ L L₀) (nil : I ^ n = ⊥)
    (ker : ∀ x, p x = 0 → x ∈ I • (⊤ : Submodule E V))
    (μ : MulCont N) (a : LC₁ N L) (U : Submodule E V)
    [Module.Free E U] [Module.Finite E U]
    (s : ∀ g x, x ∈ U → L g x ∈ U)
    (iso : ∀ x ∈ U, ∀ y ∈ U, f.pair x y = 0)
    (h₀ : ∀ x, (∀ g, L₀ g x - x ∈ T.image U) → x ∈ T.image U)
    (h₂ : ∀ z, LC₂ N z → (∀ g h, z g h ∈ T.image U) → d2 L₀ z = 0 →
      ∃ y, LC₁ N y ∧ (∀ g, y g ∈ T.image U) ∧ d1 L₀ y = z) :
    Chart p I f χ f₀ χ₀ (Positive.ordinary μ a U s) (T.ordinary μ a U s) where
  terms := Positive.ordinary_terms k μ a U s
  good := Positive.ordinary_good μ a U s f χ iso
  good₀ := Positive.ordinary_good μ (T.action a) (T.image U) (T.stable U s) f₀ χ₀ (T.iso U iso)
  positive := PositiveTerms.ordinary nil ker μ a (T.action a) U (T.image U) s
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

omit [StarRing E] [Group G] in
theorem zero_values2 (N : G → Filter G) :
    (⊥ : Submodule E (G → G → V)) = values2 ⊥ N := by
  symm
  apply bot_unique
  intro z h
  exact (Submodule.mem_bot E).mpr (funext fun g => funext fun i =>
    (Submodule.mem_bot E).mp (h.2 g i))

/-- A two-term local condition continues by zero in every higher degree. -/
def truncated {P : Positive L N} {Q : Positive L₀ N}
    (a : P.Terms) (b : P.Good f χ) (c : Q.Good f₀ χ₀)
    (d : PositiveTerms p I P Q) (e : LowTerms p P Q) (j : LocalComparison Q)
    (p₂ : P.u2 = ⊥) (p₃ : P.u3 = ⊥) (q₂ : Q.u2 = ⊥) (q₃ : Q.u3 = ⊥) :
    Chart p I f χ f₀ χ₀ P Q where
  terms := a
  good := b
  good₀ := c
  positive := d
  low := e
  erase := erase_short Q q₂
  compare := j
  U := ⊥
  U₀ := ⊥
  free := inferInstance
  finite := inferInstance
  stable g x hx := by rw [(Submodule.mem_bot E).mp hx,map_zero]; exact Submodule.zero_mem _
  stable₀ g x hx := by rw [(Submodule.mem_bot k).mp hx,map_zero]; exact Submodule.zero_mem _
  degree2 := p₂.trans (zero_values2 N)
  degree3 := p₃.trans (zero_values3 N)
  degree2₀ := q₂.trans (zero_values2 N)
  degree3₀ := q₃.trans (zero_values3 N)
  red x hx := by rw [(Submodule.mem_bot E).mp hx,map_zero]; exact Submodule.zero_mem _
  onto y hy := ⟨0,Submodule.zero_mem _,(map_zero p).trans ((Submodule.mem_bot k).mp hy).symm⟩

def silent (p : V →+ W) (I : Ideal E) (f : Translation.Form E V) (χ : G →* E)
    (f₀ : Translation.Form k W) (χ₀ : G →* k) (L : G →* Module.End E V)
    (L₀ : G →* Module.End k W) (N : G → Filter G)
    (fixed : ∀ x, (∀ g, L₀ g x = x) → x = 0) :
    Chart p I f χ f₀ χ₀ (Positive.silent L N) (Positive.silent L₀ N) :=
  truncated (Positive.silent_terms _ _) (Positive.silent_good _ _ _ _)
    (Positive.silent_good _ _ _ _) (PositiveTerms.silent p I L L₀ N)
    (LowTerms.silent p L L₀ N) (LocalComparison.silent fixed) rfl rfl rfl rfl

section Jet
open DualNumber TrivSqZeroExt Frobenius
open scoped Selmer.Pairing
variable {R Γ Λ ι : Type*} [CommRing R] [Algebra k R] [StarRing R] [Group Γ] [Group Λ]
  [Module R V] {F : Translation.Form R V} {c : Cochain F Γ ι}
  {π : Λ →* Γ} {H : Λ →* Module.End k W}

/-- Restrict the single global reduction to any local group. -/
def Transition.jet (D : JetReduction c π f₀ H) (dir : Direction Γ R) (r : G →* Λ)
    (nd : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0)
    {ψ : Λ →* k} (hχ : ∀ g, c.χ (π g) = algebraMap k R (ψ g)) :
    Transition D.jet (Jet.form F) (((Jet.chi c).comp π).comp r) f₀
      (ψ.comp r) (((Jet.L c dir).comp π).comp r) (H.comp r) where
  ρ := D.aug
  surj a := ⟨inl (algebraMap k R a),D.ρ.commutes a⟩
  onto := D.onto
  smul := D.jet_smul (D.smul_of_pair nd)
  act g := D.action dir (r g)
  pair := D.form
  char g := by
    change D.ρ (c.χ (π (r g))) = ψ (r g)
    rw [hχ,D.ρ.commutes]
    rfl

end Jet

section Family
variable {S : Type*} {A : Sites G S} {O : ∀ v, A.D v → Filter (A.D v)}
  {F : Diagram A L N O} {H : Diagram A L₀ N O}

abbrev Family (p : V →+ W) (I : Ideal E) (f : Translation.Form E V) (χ : G →* E)
    (f₀ : Translation.Form k W) (χ₀ : G →* k) (F : Diagram A L N O) (H : Diagram A L₀ N O) :=
  ∀ v, Chart p I f (χ.comp (A.loc v)) f₀ (χ₀.comp (A.loc v)) (F.pos v) (H.pos v)

namespace Family
variable (C : Family p I f χ f₀ χ₀ F H)

def tail : Extension F where
  U v := (C v).U
  stable v := (C v).stable
  degree3 v := (C v).degree3

def residualTail : Extension H where
  U v := (C v).U₀
  stable v := (C v).stable₀
  degree3 v := (C v).degree3₀

theorem free (v : S) : Module.Free E (C.tail.U v) := (C v).free
theorem finite (v : S) : Module.Finite E (C.tail.U v) := (C v).finite
theorem degree2 (v : S) : (F.pos v).u2 = values2 (C.tail.U v) (O v) := (C v).degree2
theorem degree2₀ (v : S) : (H.pos v).u2 = values2 (C.residualTail.U v) (O v) := (C v).degree2₀

end Family
end Family

end Chart
end Selmer.ContinuousFibre

#print axioms Selmer.ContinuousFibre.Chart.ordinary
#print axioms Selmer.ContinuousFibre.Chart.silent
#print axioms Selmer.ContinuousFibre.Chart.Transition.jet
#print axioms Selmer.ContinuousFibre.Chart.Family.tail
#print axioms Selmer.ContinuousFibre.Chart.Family.residualTail
