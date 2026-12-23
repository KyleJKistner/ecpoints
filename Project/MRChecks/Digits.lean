import MRChecks.Expansion
import MRChecks.Faces

/-!
# The top coefficient paired at the last digit

Projection of the old product extracts the top squarefree coefficient.
For the product with a pure top term, only the constant coefficient of
the dual action remains. It agrees with the dual upper action at the
corrected value, for an arbitrary number of switches.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Digits
open Finset MRChecks.Action MRChecks.Interpolation MRChecks.Power MRChecks.Expansion

variable {ι R S G M T : Type} [DecidableEq ι] [CommRing R] [CommRing S]
    [Group G] [AddCommGroup M] [Module S M] [DistribMulAction G M]
    [AddCommGroup T] [DistribMulAction G T]
    {π : R} {z : ι} {J : Finset ι} (A : Box π z J G S M T)

def upper (f : G → A.U) (g : G) := A.hi (f g)
def near (f : G → A.U) := ∀ g, ∃ w, f g - eval π (A.raw g) (insert z J) = π^2 • w

theorem constant {f : G → A.U} (e : near A f) (g : G) :
    ∃ w, f g = A.raw g ∅ + π • w := by
  obtain ⟨w,e₁⟩ := e g
  obtain ⟨v,e₂⟩ := Faces.remainder π (A.raw g) (insert z J)
  refine ⟨v + π • w,?_⟩
  rw [smul_add,← mul_smul,← pow_two,← add_assoc,← e₂,← e₁]
  abel

theorem reduces (g : G) (u : A.U) (l : List ι) :
    A.red (factor π (A.a g) (insert z J) l • u) = A.red u := by
  induction l with
  | nil => simp [factor]
  | cons i l ih =>
    rw [factor,mul_smul]
    split
    · rw [add_smul,one_smul,map_add,ih,mul_smul,map_smul,A.killed,add_zero]
    · rw [one_smul,ih]

theorem bottom (g h : G) :
    A.read ∅ (g • old A h) = A.red (A.base g (A.raw h ∅)) := by
  have first (l : List ι) (v : Finset ι → A.V) : act (0:R) (A.a g) l v ∅ = v ∅ := by
    induction l <;> simp_all [act,adjust]
  unfold old
  rw [A.old_action _ _ _ (empty_subset _),first]

theorem same {f : G → A.U} (e : near A f) (g h : G) :
    ∃ v, g • upper A f h = A.hi v ∧ A.red v = A.read ∅ (g • old A h) := by
  unfold upper
  rw [A.upper_action]
  refine ⟨_,rfl,?_⟩
  obtain ⟨v,hv⟩ := constant A e h
  rw [reduces,bottom,hv,map_add,map_add,map_smul,map_smul,A.killed,add_zero]

variable {N T' C D : Type} [AddCommGroup N] [Module S N] [DistribMulAction G N]
  [AddCommGroup T'] [DistribMulAction G T'] [AddCommGroup C] [AddCommGroup D]
  (Y : Box π z J G S N T')
  (B : M →+ N →+ C) (B' : T →+ T' →+ D) (proj : C →+ D)

/-- dot takes its values in the final scalar module, so it includes
the multiplication by the power of the uniformizer. -/
structure Pairing where
  dot : A.V →+ Y.V →+ D
  old_coeff : ∀ x y, proj (B x y) =
    ∑ H ∈ J.powerset, dot (A.read H x) (Y.read (J \ H) y)
  last : ∀ x y, B' (finalDigit A x) (Y.hi y) = dot (A.red x) (Y.red y)

theorem matching (q : Pairing A Y B B' proj) {y : G → Y.U} (e : near Y y)
    (x : A.U) (g h : G) :
    B' (finalDigit A x) (g • upper Y y h) = proj (B (insertTop A x) (g • old Y h)) := by
  obtain ⟨v,hv,red⟩ := same Y e g h
  rw [hv,q.last,red,q.old_coeff,sum_eq_single_of_mem J (mem_powerset.mpr (Subset.refl _))]
  · unfold insertTop
    rw [A.coeff _ _ (Subset.refl _),ite_eq_left rfl,sdiff_self]
    rfl
  · intro H hh ne
    unfold insertTop
    rw [A.coeff _ _ (mem_powerset.mp hh),ite_eq_right ne,map_zero]
    rfl

end MRChecks.Digits
#print axioms MRChecks.Digits.matching
