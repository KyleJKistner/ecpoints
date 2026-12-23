import MRField.Release.QACornerFinite
import MRField.Release.QACornerSelected
import MRField.Release.QACornerReturn
import MRField.Release.ScoutLatTest

/-!
# Witnesses for the two arithmetic finite-cup tests

Take an integral cochain at the chosen prolongation. Extend its finite
reading freely to the global group. A returned witness gives exactly
the geometric test needed at the compatible completion.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7900
namespace QACorner.Kummer
open MRField MRField.Orbit MRField.Arch MRScout MRScout.Selected MRScout.Lattice
open OAI.NumberTheory.Transcendence Arith Arith.Local
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    (A : SAV.AbVar k) {p t : ℕ} [Fact p.Prime]
    (φ : SAV.GK K →* Indices p t) (hc : IsLocallyConstant φ)
    {ℓ : ℕ} [Fact ℓ.Prime] (i : qbar →+* Qpbar ℓ)
    {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {F : AddMonoid.End N} (r : ℕ) (u : M →+ N)
    (back : M →+ Change.fibre A p t K)
local notation "J" => number K
local notation "w" => completion k K i
local notation "G" => SAV.GK K
local notation "H" => localGal J i
local notation "τ" => localMap (k := K) i

def witness (x : G → level F r) : Prop :=
  letI := scalars k K
  Test (Change.model A (φ.comp (w).res) (Change.local_char w φ hc)) u
    ((Change.embed A p t w).comp back) (fun g => (x ((w).res g)).val)

variable {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    (R : V → level F r) (C : Submodule (Coeff.O p t) (localGal (number K) i → V))

theorem values (h : ∀ c ∈ C, ∃ y : H → M, (∀ a, u (y a) = (R (c a)).val) ∧
    back ∘ y ∈ (rule A φ hc (point i)).test) :
    Projection.LocalValues i R C (witness A φ hc i r u back) := by
  let := scalars k K
  intro c hc'
  obtain ⟨y,ey,z,hz⟩ := h c hc'
  let x : G → level F r := Function.extend τ (R ∘ c) 0
  have ex (a : H) : x (τ a) = R (c a) := (injective_localMap K i).extend_apply _ _ _
  refine ⟨x,ex,z,fun g => ?_⟩
  obtain ⟨a,rfl⟩ := pull_surjective J i g
  have yy := (congrArg x (completion_res k K i a)).trans (ex a)
  exact ⟨y a,(ey a).trans (congrArg Subtype.val yy).symm,hz a⟩

variable {E : AddMonoid.End M} {l : ℕ}
    (s : Scale (Primary.operator p (Change.D A p t K)) E l)
    (comm : ∀ x, u (E x) = F (u x)) (q : Readings (Coeff.pi p t) V F)
local notation "j" => AddSubgroup.subtype (AddCommGroup.primaryComponent (Change.fibre A p t K) p)
local notation "ram" => ramified p t (pointAction A K) φ hc
local notation "d" => rule A φ hc (point i)

theorem from_return (hr : (d).Returns p (s.back.comp s.out)) :
    Projection.LocalValues i (q.cut r) (q.condition ((d).through ram s u comm))
      (witness A φ hc i r u ((j).comp s.back)) := by
  apply values
  intro c h
  exact (d).returned ram s u comm hr (h r)

end QACorner.Kummer
#print axioms QACorner.Kummer.values
#print axioms QACorner.Kummer.from_return
