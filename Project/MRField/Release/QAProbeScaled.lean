import MRField.Release.QAProbeSwitches

/-! A cleared projection to the lattice of an Expansion.Box. These are
ordinary linear equations on the integral spaces. Separation of digits,
the residual coordinates and the action identities are consequences. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6400
namespace QAProbe
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions MRChecks.Cochains MRChecks.Primitive
open Panel MRField.Orbit
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

local notation "G₀" => GK (Arch.number k)

namespace Side
variable {V : Type} [AddCommGroup V] {j : Fin l} {B : Finset (Fin l)}
    (X : Side (GK (Arch.number k)) (Coeff.pi p t) p j B V)

def reduce : X.box.U →+ V := X.coord.comp X.box.red.toAddMonoidHom

theorem kill (u : X.box.U) : X.reduce (Coeff.pi p t • u) = 0 := by
  change X.coord (X.box.red _) = _
  rw [map_smul,X.box.killed,map_zero]

/-- Multiplication by π^d clears both the constituent projection and
the lattice scale. Fullness is only required after inverting π. -/
structure Scale (A : SAV.AbVar k) where
  f : Trace A p t →ₗ[Coeff.O p t] X.box.U
  d : ℕ
  full : ∀ u : X.box.U, ∃ n : ℕ, ∃ x, f x = Coeff.pi p t ^ n • u

variable {X}
namespace Scale
variable (L : X.Scale A)

def digit : Digit p t (MRField.Geom A) V :=
  Digit.cleared L.f L.d X.reduce X.box.regular X.kill

theorem digit_eq {x : Trace A p t} {u : X.box.U} (he : L.f x = Coeff.pi p t ^ L.d • u) :
    L.digit.read x = X.coord (X.box.red u) :=
  Digit.cleared_eq L.f L.d X.reduce X.box.regular X.kill he

theorem transfer {g : GK (Arch.number k)} {a : Coeff.O p t}
    (he : ∀ x, X.box.base g (L.f x) = a • L.f x) (y : X.box.U) :
    X.box.base g y = a • y := by
  obtain ⟨n,x,hx⟩ := L.full y
  apply X.box.regular n
  change Coeff.pi p t ^ n • X.box.base g y = Coeff.pi p t ^ n • (a • y)
  rw [← map_smul,smul_comm _ a,← hx,he]

variable (F) (ht : t ≤ m) (sign : Bool) (shift : Trace A p t) (u v : F.Vertex)

structure Along (R : Digit p t (MRField.Geom A) V) : Prop where
  digit : R = L.digit
  action : ∀ g x, X.box.base g (L.f x) = L.f (original F j ht sign u g x)
  switches : ∀ g i, i ∈ B → X.box.a g i = slopeAt F j ht sign u v g i
  projected : ∀ g H, H ⊆ B →
    L.f (oldCoeff F j ht sign shift u v g H) = Coeff.pi p t ^ L.d • X.box.raw g H

variable {L F ht sign shift u v} {R : Digit p t (MRField.Geom A) V}

theorem Along.coeff (H : L.Along F ht sign shift u v R) (g : G₀)
    (I : Finset (Fin l)) (hi : I ⊆ B) :
    X.read (X.cochain g) I = R.read (oldCoeff F j ht sign shift u v g I) := by
  rw [X.read_old g hi,H.digit,L.digit_eq (H.projected g I hi)]

theorem Along.fixed (H : L.Along F ht sign shift u v R) (g : G₀)
    (hg : ∀ x, original F j ht sign u g x = x) (y : X.box.U) :
    X.box.base g y = y := by
  have e := L.transfer (g := g) (a := 1) (fun x => by rw [H.action,hg,one_smul]) y
  exact e.trans (one_smul _ _)

end Scale
end Side

namespace ReadingPlan
variable (P : ReadingPlan A m t W) (F) (v : Fin 3 → F.Vertex) (b : Boxes W)

/-- Both cleared sides of a §6 pair, before imposing any local test. -/
structure Scaled where
  T : Twin G₀ (Coeff.pi p t) P.z W
  L : T.X.Scale A
  R : T.Y.Scale A
  left : L.Along F P.ht P.red.sign (P.red.shift P.red.sign) (v 0) (alternative F W v b) P.red.left
  right : R.Along F P.ht (!P.red.sign) (P.red.shift (!P.red.sign)) (v 0)
    (alternative F W v b) P.red.right

variable {P F v b}
namespace Scaled
variable (S : P.Scaled F v b)

theorem models : P.Models F (v 0) (alternative F W v b) S.T := fun g I hI =>
  Prod.ext (S.left.coeff g I hI) (S.right.coeff g I hI)

def realization (hs : badPlaces A p ⊆ s.S) (apart : Apart F W v) (gen : P.Rotates F v) :
    P.Realization F v b where
  T := S.T
  coeff := S.models
  left u := by
    constructor
    · intro i y
      rw [S.left.fixed _ (P.mark_base F v hs apart _ u i)]
    intro i j hj
    rw [S.left.switches _ _ hj]
    exact P.mark_left F v apart gen _ b u i j
  right u := by
    constructor
    · intro i y
      rw [S.right.fixed _ (P.mark_base F v hs apart _ u i)]
    intro i j hj
    rw [S.right.switches _ _ hj]
    exact P.mark_right F v apart gen _ S.T.Y.box.zero b u i j

end Scaled
end ReadingPlan
end QAProbe
#print axioms QAProbe.Side.kill
#print axioms QAProbe.Side.Scale.digit_eq
#print axioms QAProbe.Side.Scale.transfer
#print axioms QAProbe.Side.Scale.Along.coeff
#print axioms QAProbe.Side.Scale.Along.fixed
#print axioms QAProbe.ReadingPlan.Scaled.models
#print axioms QAProbe.ReadingPlan.Scaled.realization
