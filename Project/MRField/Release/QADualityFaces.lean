import MRField.Release.QADualityColors

/-!
# Projected data on the proper faces

All the input colors can come from the full trace modules. No hypothesis
is made about the upper vertex. The local data and detecting lists can
be supplied separately after the common constituent has been chosen.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 7800
namespace QADuality
open MRField Orbit SAV QAInterp MRChecks.Power MRScout.Lattice
open scoped Classical
variable {k : Type} [Field k] (A : SAV.AbVar k) {p a : ℕ} [hp : Fact p.Prime]
local notation "G" => GK k
local notation "Y" => QAInterp.Trace A p a
local notation "V" => Change.fibre A p a k
local notation "X" => Tors A p a k
local notation "D" => Change.D A p a k
local notation "E" => param A p a k
local notation "R" => Coeff.O p a
local notation "ϖ" => Coeff.pi p a
local notation "ρ" => QAInterp.rep (pointAction A k) p a
local notation "γ" => untwisted (pointAction A k) p a
open AlgebraicGeometry OAI.NumberTheory.Transcendence MRScout.Abelian
variable {A} [Algebra k ℂ] {L : (group A).alg.X.Line}
    {T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L}
    {j : AlgebraicClosure k →ₐ[k] ℂ}
local notation "Q" => Fraction.RatRing p (AddMonoid.End (Tors A p a k))
namespace Choice
variable {I : Type} {x : I → Fraction.RatRing p (AddMonoid.End (Tors A p a k))}
   (P : ∀ i, Projection A T j (x i)) {m l M d n : ℕ}

variable [NumberField k]
    (F : Grid k p m a l M) (u v : Fin l → Fin M)
    (τ : Fin l → Fin M → GK k) (lists : Bool → Fin d → GK k)
local notation "χ₀" => fun S => F.χ (vertex u v S)


def record (n : ℕ) (S : Finset (Fin l)) :=
  paint P τ lists m n (vertex u v S) ((χ₀) S)

def Matched (n : ℕ) (B : Finset (Fin l)) (i : I) : Prop :=
  (∀ S ⊂ B, Joint P m ((χ₀) S) i) ∧
  ∀ b, ∀ H ⊂ B, QAInterp.Mono ϖ τ (lists b) u v H ((side P i b).values b F u v) n

variable {B : Finset (Fin l)} {i : I}

theorem on_faces [Fintype I] (hT : T.Positive)
    (hx : ∀ i, x i ∈ generated A p a k) (one : ∑ i, x i = 1)
    (h : atLayer A p a (m+1) ((χ₀) ∅))
    (mono : ∀ H ⊂ B, ∀ S ⊆ H, ∀ U ⊆ H,
      record P F u v τ lists n S = record P F u v τ lists n U) :
    ∃ i, Matched P F u v τ lists n B i := by
  obtain ⟨i,e⟩ := present P hT hx one h
  have same (S : Finset (Fin l)) (hs : S ⊂ B) : label P m ((χ₀) S) = some i :=
    (congrArg Prod.fst (mono S hs S (Finset.Subset.refl _) ∅ (Finset.empty_subset _))).trans e
  refine ⟨i,fun S hs => label_spec P (same S hs),?_⟩
  intro b H hH S hs U hu
  exact read_eq P τ lists (same S (Finset.ssubset_of_subset_of_ssubset hs hH))
    (mono H hH S hs U hu) b

namespace Matched
variable {P F u v τ lists}
    (e : Matched P F u v τ lists n B i) (b : Bool) {S : Finset (Fin l)}
    (h : S ⊂ B)
include e h

theorem valid : (side P i b).Valid m b ((χ₀) S) ((side P i b).values b F u v S) :=
  (side P i b).valid b _ (e.1 S h b)

theorem primitive :
    (side P i b).values b F u v S ∉ multiples ϖ 1 (G → (side P i b).lattice) :=
  (side P i b).value_primitive b _ (e.1 S h b)

theorem good {W : Type} (places : W → Set (GK k)) (ψ : W → GK k → Indices p a)
    (away : Set (GK k)) (loc : LocalData A F u v b places ψ away τ S) :
    Good (T := ↥(side P i b).lattice) F u v (actSign p a b) (side P i b).representation
      ((side P i b).localTests places ψ) away τ ((side P i b).values b F u v) S :=
  (side P i b).good b F u v places ψ away τ S (e.1 S h b) loc

end Matched
end Choice
end QADuality
#print axioms QADuality.Choice.on_faces
#print axioms QADuality.Choice.Matched.valid
#print axioms QADuality.Choice.Matched.primitive
#print axioms QADuality.Choice.Matched.good
