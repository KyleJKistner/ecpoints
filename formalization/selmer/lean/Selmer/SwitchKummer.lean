import Selmer.OrdinaryControl
import Selmer.SwitchMatrix
import Selmer.PositiveQuotientChange
import Selmer.KummerPreimagePlaces

/-!
# Local input for all switch vectors

Use an ordinary line, a geometric division tower or a silent condition at each place.
The finite and infinite local conditions are specified separately. Their
preimage identity follows from the corresponding local comparison.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing
open Boundary ContinuousFibre PositiveQuotient

variable {J Y k W Γ : Type*} [CommRing J] [AddCommGroup Y] [Module J Y]
  [Field k] [AddCommGroup W] [Module k W] [Group Γ]

/-- Invariant vanishing in the common residue suffices for the whole
primary module. -/
theorem fixed_of_residue {π : J} {L : Γ →* Module.End J Y} {L₀ : Γ →* Module.End k W}
    (fixed : ∀ x, (∀ g, L₀ g x = x) → x = 0)
    (primary : ∀ y : Y, ∃ n : ℕ, π ^ n • y = 0)
    (i : W →+ Y) (inj : Function.Injective i)
    (act : ∀ g w, i (L₀ g w) = L g (i w))
    (tors : ∀ y : Y, π • y = 0 → ∃ w, i w = y)
    (y : Y) (hy : ∀ g, L g y = y) : y = 0 := by
  obtain ⟨n,hn⟩ := primary y
  induction n generalizing y with
  | zero => simpa using hn
  | succ n ih =>
    rw [pow_succ,mul_smul] at hn
    have z := ih (π • y) (fun g => by rw [map_smul,hy]) hn
    obtain ⟨w,rfl⟩ := tors y z
    rw [fixed w (fun g => inj ((act g w).trans (hy g))),map_zero]

variable {R G I S : Type*} [CommRing R] [CommGroup G] [Fintype G] [DecidableEq G]
  [Fintype I] [DecidableEq I] {A : Sites Γ S} {N : Γ → Filter Γ}
  {O : ∀ v, A.D v → Filter (A.D v)}
  (a : Γ →* Matrix I I R) (ν : Γ →* G) (χ : G →* R)
  (F : Diagram A (universal a ν) N O)
  (H : Diagram A (specialized a ν χ) N O)

/-- Equality of the actual images in each degree. There is no assertion
about the image of the positive condition on cohomology. -/
structure Matching : Prop where
  zero : ∀ v y, y ∈ (H.pos v).u0 ↔ ∃ x ∈ (F.pos v).u0, vector χ x = y
  one : ∀ v y, y ∈ (H.pos v).u1 ↔ ∃ x ∈ (F.pos v).u1, (vector χ).compLeft (A.D v) x = y
  two : ∀ v y, y ∈ (H.pos v).u2 ↔ ∃ x ∈ (F.pos v).u2,
    ((vector χ).compLeft (A.D v)).compLeft (A.D v) x = y

theorem Matching.terms [Finite R] (h : Matching a ν χ F H)
    (split : ∀ v, SplitTerms (F.pos v)) (v : S) :
    Terms (vector χ) (RingHom.ker (eval χ)) (F.pos v) (H.pos v) := by
  have ker := (QuotientKernel.vector (ι := I) (eval_surjective χ)).kernel
  exact ⟨Descent.of_split (split v).1 ker (h.zero v),
    Descent.one _ (split v).2.1 ker (h.one v),Descent.two _ (split v).2.2 ker (h.two v)⟩

structure Integral (L₀ : Γ →* Module.End k W) (π : J) (m : ℕ) (fJ : J →+* R)
    (Y : Type*) [AddCommGroup Y] [Module J Y] where
  fibre : Diagram A (specialized a ν χ) N O
  matching : Matching a ν χ F fibre
  action : Γ →* Module.End J Y
  seq : GlobalTorsion.Sequence fJ (π ^ m) (specialized a ν χ) action
  orbits : GlobalTorsion.Orbits action N
  primary : ∀ y : Y, ∃ n : ℕ, π ^ n • y = 0
  i : W →+ Y
  inj : Function.Injective i
  act : ∀ g w, i (L₀ g w) = action g (i w)
  tors : ∀ y : Y, π • y = 0 → ∃ w, i w = y
  places : ∀ v, Submodule J (FibreSubgroup.H1 (action.comp (A.loc v)) (O v))
  geometric : ∀ v, KummerPreimage.Certified.{_,_,_,_,_,0,0,0,0}
    (seq.restrict (A.loc v)) (fibre.pos v) (places v) ∨
    KummerPreimage.Ordinary (seq.restrict (A.loc v)) (fibre.pos v) (places v)

variable {a ν χ F} [StarRing R] [Finite R] [StarRing J]
  {π : J} {m : ℕ} {fJ : J →+* R} {L₀ : Γ →* Module.End k W}

omit [StarRing R] [Finite R] [StarRing J] in
theorem Integral.local_control (K : Integral a ν χ F L₀ π m fJ Y) :
    FibreSubgroup.Local K.fibre ∧ K.seq.Preimage K.fibre K.places := by
  have both (v : S) : FibreSubgroup.AtPlace (K.fibre.pos v) ∧
      ∀ x, x ∈ LinearMap.range (FibreSubgroup.positiveMap (K.fibre.pos v)) ↔
        (K.seq.restrict (A.loc v)).mapH (O v) x ∈ K.places v := by
    rcases K.geometric v with h | h
    · exact KummerPreimage.comparisons _ _ _ h
    · exact KummerPreimage.Ordinary.comparisons _ _ _ h
  exact ⟨fun v => (both v).1,fun v => (both v).2⟩

/-- Construct all the specialized comparison fields, including the local
preimage identity and vanishing of fixed vectors in the divisible module. -/
def Integral.atCharacter
    (K : Integral a ν χ F L₀ π m fJ Y)
    (split : ∀ v, SplitTerms (F.pos v)) (fixed : ∀ w, (∀ g, L₀ g w = w) → w = 0) :
    AtCharacter a ν χ F J Y π m fJ where
  fibre := K.fibre
  pos v := (Matching.terms _ _ _ _ _ K.matching split v).toFibre
  comparison := K.local_control.1
  action := K.action
  seq := K.seq
  orbits := K.orbits
  fixed := fixed_of_residue fixed K.primary K.i K.inj K.act K.tors
  places := K.places
  preimage := K.local_control.2

end Selmer.SwitchRing

#print axioms Selmer.SwitchRing.fixed_of_residue
#print axioms Selmer.SwitchRing.Matching.terms
#print axioms Selmer.SwitchRing.Integral.local_control
#print axioms Selmer.SwitchRing.Integral.atCharacter
