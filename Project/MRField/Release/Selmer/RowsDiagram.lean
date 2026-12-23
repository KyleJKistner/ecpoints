import MRField.Release.Selmer.RowsReduction
import MRField.Release.Selmer.ProjectiveTablesFibre

/-!
# The radical chase on the continuous fibre diagram

The degreewise assumptions reduce to the original coefficient module
and the positive local summands. The global and correction cochains are
all continuous functions, with no finite model assumed.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ResidualRows

open Primitive Filter Bar Boundary RawFibre Subcomplex ContinuousFibre

variable {E k V W Γ S : Type*} [CommRing E] [Field k]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module k W] [Group Γ]
  {L : Γ →* Module.End E V} {L₀ : Γ →* Module.End k W}
  {A : Sites Γ S} {N : Γ → Filter Γ} {M : ∀ v, A.D v → Filter (A.D v)}

/-- The three local assertions used in termwise reduction. -/
structure PositiveTerms (p : V →+ W) (I : Ideal E) (P : Positive L N)
    (Q : Positive L₀ N) : Prop where
  lift : ∀ x ∈ Q.u1, ∃ a ∈ P.u1, ∀ g, p (a g) = x g
  reduce : ∀ z ∈ P.u2, (fun g h => p (z g h)) ∈ Q.u2
  kernel : ∀ z : P.u2, (∀ g h, p (z.val g h) = 0) → z ∈ I • (⊤ : Submodule E P.u2)


/-- Local H²(U) = 0 on positive cochains. -/
def Erase (P : Positive L₀ N) : Prop :=
  ∀ z ∈ P.u2, d2 L₀ z = 0 → ∃ a ∈ P.u1, d1 L₀ a = z

theorem erase_short (P : Positive L₀ N) (hz : P.u2 = ⊥) : Erase P := by
  intro z h _
  rw [hz,Submodule.mem_bot] at h
  refine ⟨0,P.u1.zero_mem,?_⟩
  rw [h]; funext g j; simp [d1]

variable (F : Diagram A L N M) (G : Diagram A L₀ N M)

def plus : Submodule k (AtOne A W) :=
  Submodule.pi Set.univ (fun v => (G.pos v).u1)

theorem mem_plus (a : AtOne A W) : a ∈ plus G ↔ ∀ v, a v ∈ (G.pos v).u1 := by
  simp only [plus,Submodule.mem_pi,Set.mem_univ,true_implies]

theorem diagram_shape (vanish : ∀ v, Erase (G.pos v)) : Shape A L₀ G.X G.Y N (plus G) where
  lift x hx b hb w := (G.mem_X _).mpr ⟨hx,(mem_plus G _).mp hb⟩
  erase z hz := by
    choose a ha da using fun v => vanish v _ (((G.mem_Y _).mp z.property).2.1 v) (hz v)
    exact ⟨a,(mem_plus G _).mpr ha,funext da⟩


variable [Finite E] {p : V →+ W} {I : Ideal E}
  (surj : Function.Surjective p)
  (coeff : ∀ x, p x = 0 → x ∈ I • (⊤ : Submodule E V))
  (positives : ∀ v, PositiveTerms p I (F.pos v) (G.pos v))

include surj coeff positives in
theorem diagram_terms : Terms A p I F.X F.Y G.X G.Y where
  lift x := by
    obtain ⟨hx,hu⟩ := (G.mem_X _).mp x.property
    obtain ⟨a,ha,ea⟩ := ProjectiveTables.c1_lift surj hx
    choose b hb eb using fun v => (positives v).lift _ (hu v)
    choose w ew using fun v => surj (x.val.2.2 v)
    exact ⟨⟨(a,b,w),(F.mem_X _).mpr ⟨ha,hb⟩⟩,Prod.ext (funext ea)
      (Prod.ext (funext fun v => funext (eb v)) (funext ew))⟩
  reduce z := by
    obtain ⟨hg,hu,hc⟩ := (F.mem_Y _).mp z.property
    refine (G.mem_Y _).mpr ⟨?_,fun v => (positives v).reduce _ (hu v),?_⟩
    · intro g h
      obtain ⟨a,ha,b,hb,h⟩ := hg g h
      exact ⟨a,ha,b,hb,fun _ u _ v => congrArg p (h _ u _ v)⟩
    · exact fun v g => (hc v g).mono fun _ e => congrArg p e
  kernel z hz := by
    refine (ProjectiveTables.y_mem I z).mpr ⟨?_,?_,?_⟩
    · exact fun g h => coeff _ (congrArg (fun t : Two A W => t.1 g h) hz)
    · exact fun v => (positives v).kernel _ (fun g h =>
        congrArg (fun t : Two A W => t.2.1 v g h) hz)
    · exact fun v g => coeff _ (congrArg (fun t : Two A W => t.2.2 v g) hz)


variable [StarRing E] [StarRing k] [TrivialStar k] {ρ : E →+* k}
  {f : Translation.Form E V} {f₀ : Translation.Form k W}
  {χ₀ : Γ →* k} {tr : A.Top E →ₗ[E] E} {tr₀ : A.Top k →ₗ[k] k}
  (act : ∀ g x, p (L g x) = L₀ g (p x))
  (pair : ∀ x y, ρ (f.pair x y) = f₀.pair (p x) (p y))
  (hρ : ∀ r ∈ I, ρ r = 0)
  (trace : ∀ z, tr₀ (top A ρ z) = ρ (tr z))
  (good : ∀ v, (G.pos v).Good f₀ (χ₀.comp (A.loc v)))
  (kill : Descends A χ₀ tr₀ N M)
  (sim : ∀ g x y, f₀.pair (L₀ g x) (L₀ g y) = χ₀ g * f₀.pair x y)
  (vanish : ∀ v, Erase (G.pos v))
  (tateDual : LocalDuality A L₀ M f₀ tr₀)
  (lag : Maximal A L₀ M (plus G) f₀ tr₀)
  (pt : CompactDuality A L₀ N M f₀ tr₀)

include surj coeff positives act pair hρ trace good kill sim vanish tateDual lag pt in
theorem diagram_radical (z : F.Y) (dz : upper A L z.val = 0)
    (test : ∀ x : F.X, F.differential₁ x ∈ I • (⊤ : Submodule E F.Y) →
      tr (left A f L z.val x.val) ∈ I) :
    ∃ x, z - F.differential₁ x ∈ I • (⊤ : Submodule E F.Y) :=
  radical_over act pair hρ trace (diagram_terms F G surj coeff positives) F.stable
    (G.admissible _ _ good) kill sim G.stable (diagram_shape G vanish) tateDual lag pt z dz test

end Selmer.ResidualRows

#print axioms Selmer.ResidualRows.diagram_radical
