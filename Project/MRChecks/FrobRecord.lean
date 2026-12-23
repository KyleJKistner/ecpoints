import MRChecks.EvaluationLists

/-!
# Reading the selected rows on a common finite quotient

Form the arithmetic quotient only after selecting the lists. Equality
on fibers and the homomorphism to the fixed field are the required
facts about it. No independence or distribution on that quotient is
part of the recording data.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.FrobRecord
open MRChecks.ScalarRows MRChecks.EvaluationLists

variable {p d : ℕ} [Fact p.Prime] {Γ B I : Type} [Group Γ] [Group B] {φ : Γ →* B}
    {S Y : Space p φ} (χ : I → Functional S) (q : Lists S Y d)

structure Quotient where
  G : Type
  [groupG : Group G]
  down : Γ →* G
  onto : Function.Surjective down
  fixed : G →* B
  agrees : ∀ g, fixed (down g) = φ g
  allowed : Set B
  respects : ∀ g h, down g = down h → ∀ j, value χ q j g = value χ q j h

attribute [instance] Quotient.groupG

variable (A : Quotient χ q)
abbrev RowsOf := {g : A.G // A.fixed g ∈ A.allowed}

def L (j : Option I) (g : A.G) := value χ q j (Function.surjInv A.onto g)

theorem evaluates (j : Option I) (g : Γ) : L χ q A j (A.down g) = value χ q j g :=
  A.respects _ _ (Function.surjInv_eq A.onto _) j

def F (j : Option I) (g : RowsOf χ q A) := L χ q A j g.val

def rowsOf (ind : ∀ j, independent (value χ q j) φ) : Rows.Restrictions (F χ q A) where
  G := A.G
  H := B
  φ := A.fixed
  allowed := A.allowed
  e := Equiv.refl _
  L := L χ q A
  row := fun _ _ => rfl
  add := by
    intro j g hg h
    obtain ⟨g,rfl⟩ := A.onto g
    obtain ⟨h,rfl⟩ := A.onto h
    rw [MonoidHom.mem_ker,A.agrees] at hg
    rw [← map_mul,evaluates,evaluates,evaluates]
    exact additive χ q j (MonoidHom.mem_ker.mpr hg) h
  ind := by
    intro j w van
    apply ind j w
    intro g hg
    rw [← evaluates χ q A j g]
    exact van _ (MonoidHom.mem_ker.mpr ((A.agrees g).trans (MonoidHom.mem_ker.mp hg)))

theorem change {r z next : ℝ} (all : complete χ)
    {σ : Γ} {y : RowsOf χ q A} (actual : y.val = A.down σ)
    (cmp : Comparison S Y σ r z next) :
    Nonempty (Rows.Change (fun j => F χ q A j y) r z next) := by
  have same : (fun j => F χ q A j y) = (fun j => value χ q j σ) := by
    funext j
    rw [F,actual,evaluates]
  rw [same]
  exact ⟨localData χ q all cmp⟩

end MRChecks.FrobRecord
#print axioms MRChecks.FrobRecord.rowsOf
#print axioms MRChecks.FrobRecord.change
