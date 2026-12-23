import MRChecks.Defect
import MRChecks.Cochains

/-!
# Two evaluations of one punctured interpolation

The integral variables are the coefficients with the top one set to
zero. Vertex equations are required only away from the puncture.
The old action is read on coefficients, the upper action on the full
evaluation. The same defect controls the derivative on the old face
and the differential at the formal upper corner.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Expansion
open Finset MRChecks.Action MRChecks.Interpolation MRChecks.Power
open MRChecks.Cochains

variable {ι R S G M T : Type} [DecidableEq ι] [CommRing R] [CommRing S]
    [Group G] [AddCommGroup M] [Module S M] [DistribMulAction G M]
    [AddCommGroup T] [DistribMulAction G T]

/-- M is the old polynomial module and T the upper finite module.
Read on H contained in J. A pack ignores all other slots. -/
structure Box (π : R) (z : ι) (J : Finset ι) (G S M T : Type)
    [Group G] [CommRing S] [AddCommGroup M] [Module S M] [DistribMulAction G M]
    [AddCommGroup T] [DistribMulAction G T] where
  out : z ∉ J
  U : Type
  V : Type
  [au : AddCommGroup U]
  [av : AddCommGroup V]
  [mu : Module R U]
  [mv : Module R V]
  regular : Power.regular π U
  killed : ∀ v : V, π • v = 0
  scalar : R →+* S
  zero : scalar π = 0
  red : U →ₗ[R] V
  pack : (Finset ι → V) → M
  read : Finset ι → M →+ V
  unique : ∀ t u : M, (∀ H ⊆ J, read H t = read H u) → t = u
  coeff : ∀ v H, H ⊆ J → read H (pack v) = v H
  respects : ∀ H, H ⊆ J → ∀ (d : R) (u : M), read H (scalar d • u) = d • read H u
  hi : U →+ T
  kills : ∀ u ∈ multiples π (#J+2) U, hi u = 0
  a : G → ι → R
  law : ∀ g h i, a (g*h) i = a g i + a h i + π * a g i * a h i
  base : G → Module.End R U
  old_action : ∀ g (v : Finset ι → U) H, H ⊆ J →
    read H (g • pack (red ∘ v)) =
      act 0 (a g) J.toList (fun I => red (base g (v I))) H
  upper_action : ∀ g u, g • hi u =
    hi (factor π (a g) (insert z J) (z::J.toList) • base g u)
  raw : G → Finset ι → U
  missing : ∀ g, raw g (insert z J) = 0
  proper : ∀ g h, ∀ I ⊂ insert z J,
    factor π (a g) I (z::J.toList) • base g (eval π (raw h) I) -
      eval π (raw (g*h)) I + eval π (raw g) I ∈ multiples π (#J+2) U

attribute [instance] Box.au Box.av Box.mu Box.mv

variable {π : R} {z : ι} {J : Finset ι} (A : Box π z J G S M T)

def old (g : G) := A.pack (A.red ∘ A.raw g)
def prime (g : G) := A.pack (A.red ∘ part z (A.raw g))
def formal (g : G) := A.hi (eval π (A.raw g) (insert z J))
def psi (g : G) := A.scalar (A.a g z)

def insertTop (e : A.U) := A.pack (fun H => if H = J then A.red e else 0)
def finalDigit (e : A.U) := A.hi (π^(#J+1) • e)

theorem additive (g h : G) : psi A (g*h) = psi A g + psi A h := by
  simp [psi,A.law,A.zero]

def row (g h : G) := fun I => A.base g (A.raw h I)

theorem on_face (g h : G) (I : Finset ι) (hI : I ⊂ insert z J) :
    factor π (A.a g) I (z::J.toList) • eval π (row A g h) I -
      eval π (A.raw (g*h)) I + eval π (A.raw g) I ∈ multiples π (#J+2) A.U := by
  unfold row
  rw [apply_map]
  exact A.proper g h I hI

theorem smaller (g h : G) (H : Finset ι) (hH : H ⊆ J) :
    A.red (Defect.err π (A.a g) J.toList (row A g h) (A.raw (g*h)) (A.raw g) H) = 0 := by
  let E := Defect.err π (A.a g) J.toList (row A g h) (A.raw (g*h)) (A.raw g)
  let L := multiples π (#J+2) A.U
  have small (I : Finset ι) (hi : I ⊆ J) : eval π E I ∈ L := by
    have e := on_face A g h I (Finset.ssubset_of_subset_of_ssubset hi (ssubset_insert A.out))
    unfold E
    rw [Defect.pointwise]
    simpa only [factor,ite_eq_right (notMem_mono hi A.out),one_mul] using e
  have above := Interpolation.proper π L E H (fun I h =>
    small I ((Finset.ssubset_iff_subset_ne.mp h).1.trans hH))
  have high : π^#H • E H ∈ L := by simpa only [sub_sub_cancel] using L.sub_mem (small H hH) above
  have bd : #H + 1 ≤ #J + 2 := by have := card_le_card hH; omega
  obtain ⟨y,hy⟩ := final_digit π A.regular (weaken π bd high)
  change A.red (E H) = 0
  rw [hy,map_smul,pow_one,A.killed]

theorem crossed : Crossed (old A) := by
  intro g h
  apply A.unique
  intro H hH
  have eq := smaller A g h H hH
  rw [Defect.err,map_add,map_sub,Action.reduction π _ _ A.red A.killed] at eq
  unfold old
  rw [map_add,A.coeff _ _ hH,A.coeff _ _ hH,A.old_action _ _ _ hH]
  simp only [Function.comp_apply,row] at eq ⊢
  rw [sub_add_eq_add_sub,sub_eq_zero] at eq
  exact eq.symm.trans (add_comm _ _)

theorem defect (g h : G) :
    ∃ e : A.U,
      d1 (prime A) g h + psi A g • (g • old A h) = insertTop A e ∧
      d1 (formal A) g h = finalDigit A e := by
  obtain ⟨e,up,down⟩ := Defect.finite π (A.a g) J.toList A.red A.killed A.regular
    (row A g h) (A.raw (g*h)) (A.raw g) z J (by simpa using A.out) A.out (on_face A g h)
  refine ⟨e,?_,?_⟩
  · apply A.unique
    intro H hH
    unfold d1 prime psi old insertTop
    rw [map_add,map_add,map_sub,A.respects H hH,A.old_action _ _ _ hH,
      A.old_action _ _ _ hH,A.coeff _ _ hH,A.coeff _ _ hH,A.coeff _ _ hH]
    have eq := down H hH
    rw [eq_neg_add_iff_add_eq,add_comm] at eq
    exact eq
  · have eq := A.kills _ up
    unfold row at eq
    rw [map_sub,map_add,map_sub,apply_map,sub_eq_zero] at eq
    unfold d1 formal finalDigit
    rw [A.upper_action]
    exact eq

theorem paired (x : G → T) (hx : Crossed x) :
    ∃ f : G → G → A.U,
      (∀ g h, d1 (prime A) g h + psi A g • (g • old A h) = insertTop A (f g h)) ∧
      (∀ g h, d1 (formal A - x) g h = finalDigit A (f g h)) := by
  choose f first second using defect A
  refine ⟨f,first,?_⟩
  intro g h
  rw [← second]
  unfold d1
  simp only [Pi.sub_apply,smul_sub,hx g h]
  abel

end MRChecks.Expansion
#print axioms MRChecks.Expansion.paired
#print axioms MRChecks.Expansion.crossed
