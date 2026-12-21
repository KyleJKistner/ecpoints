import Selmer.ContinuousFibreDiagram
import Selmer.DirichletCharacters
import Selmer.ResidualSplitting

/-!
# Continuous old Selmer cycles and the finite symmetric record

The old complex, over the original coefficient ring, supplies actual
degree-one cocycles before any new characters are introduced. The two
equations used to construct the scalar cup primitive come from the
global and shifted local components of that same differential.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.OldContinuous
open Filter Primitive Boundary ContinuousFibre Frobenius

variable {R W Γ S ι : Type*} [CommRing R] [AddCommGroup W] [Module R W] [Group Γ]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {L : Γ →* Module.End R W} {F : Diagram A L N O}

/-- Forget markings, retaining the actual old local groups. -/
def places (F : Diagram A L N O) : Places S Γ N where
  D := A.D
  grp := A.grp
  loc := A.loc
  M := O
  cont := F.loc

/-- A family of integral cycles, with all local components. -/
structure Columns (F : Diagram A L N O) (ι : Type*) where
  col : ι → F.X
  closed : ∀ i, F.differential₁ (col i) = 0

namespace Columns
variable (x : Columns F ι)

def global (g : Γ) (i : ι) := (x.col i).val.1 g
def localImage (v : S) (g : A.D v) (i : ι) := (x.col i).val.2.1 v g
def primitive (v : S) (i : ι) := (x.col i).val.2.2 v

theorem raw_closed (i : ι) : RawFibre.diff A L (x.col i).val = 0 :=
  congrArg Subtype.val (x.closed i)

theorem global_mul (g h : Γ) (i : ι) :
    x.global (g*h) i = x.global g i + L g (x.global h i) := by
  have e := congrArg (fun z : RawFibre.Two A W => z.1 g h) (x.raw_closed i)
  change L g (x.global h i) - x.global (g*h) i + x.global g i = 0 at e
  exact sub_eq_zero.mp (by rw [← neg_eq_zero,← e]; abel)

theorem rel (v : S) (g : A.D v) (i : ι) :
    x.global (A.loc v g) i - x.localImage v g i =
      L (A.loc v g) (x.primitive v i) - x.primitive v i :=
  sub_eq_zero.mp (congrArg (fun z : RawFibre.Two A W => z.2.2 v g) (x.raw_closed i))

theorem lc_global (i : ι) : LC₁ N (fun g => x.global g i) :=
  ((F.mem_X _).mp (x.col i).property).1

theorem local_mem (v : S) (i : ι) : (fun g => x.localImage v g i) ∈ (F.pos v).u1 :=
  ((F.mem_X _).mp (x.col i).property).2 v

variable [DecidableEq ι]

def ofClosed (h : (ι → R) →ₗ[R] F.X) (closed : ∀ a, F.differential₁ (h a) = 0) :
    Columns F ι where
  col i := h (Pi.single i 1)
  closed i := closed (Pi.single i 1)

end Columns

variable [StarRing R] {f : Translation.Form R W} {χ : Γ →* R}

/-- Representation and local form data, independent of the old lifts. -/
structure Data (F : Diagram A L N O) (f : Translation.Form R W) (χ : Γ →* R) : Prop where
  scalar : LC₁ N χ
  fixed : ∀ g, star (χ g) = χ g
  sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y
  good : ∀ v, (F.pos v).Good f (χ.comp (A.loc v))

namespace Data

variable (D : Data F f χ) (x : Columns F ι)

def cycles : Cycles f ι N where
  L := L
  χ := χ
  χ_star := D.fixed
  sim := D.sim
  x := x.global
  x_mul := x.global_mul
  lc_L := F.act
  lc_χ := D.scalar
  lc_x := x.lc_global

def fibre (v : S) : (D.cycles x).Fibre ((places F).loc v) where
  p := x.localImage v
  u := x.primitive v
  rel := x.rel v

theorem positive : (D.cycles x).PositiveExact (A := places F) (D.fibre x) :=
  fun v i j => (F.admissible f χ D.good).positive_exact (x.col i) (x.col j) v

variable (inj : InjectiveH₂ (places F) χ) {t : R} (half : t+t = 1)

def unsymmetrized : Cochain f Γ ι :=
  (D.cycles x).cochain (A := places F) (D.fibre x) (D.positive x) inj

def signed : Cochain f Γ ι := (D.unsymmetrized x inj).symmetrize half

theorem symmetric : (D.signed x inj half).Symmetric :=
  (D.unsymmetrized x inj).symmetrize_symmetric half

theorem lc_signed (i j : ι) :
    LC₁ N (fun g => (D.signed x inj half).b g i j) := by
  let z := D.unsymmetrized x inj
  have hb (a b : ι) : LC₁ N (fun g => z.b g a b) :=
    (D.cycles x).lc_b (A := places F) (D.fibre x) (D.positive x) inj a b
  have hx (a : ι) : LC₁ N (fun g => z.x g a) := x.lc_global a
  intro g
  refine (((hb i j g).and (hb j i g)).and ((hx i g).and (hx j g))).mono fun h e => ?_
  change (z.symmetrize half).b h i j = (z.symmetrize half).b g i j
  simp only [Cochain.symmetrize, Matrix.of_apply,e.1.1,e.1.2,e.2.1,e.2.2]


section Recording
variable {Λ G : Type*} [Group Λ] [Group G]
  {M : Λ → Filter Λ} (π : Λ →* Γ) (ρ : Λ →* G)
  (action : ∀ g h, ρ g = ρ h → L (π g) = L (π h))
  (scalar : ∀ g h, ρ g = ρ h → χ (π g) = χ (π h))
  (cont : ∀ g, Tendsto π (M g) (N (π g))) (lc : LC₁ M ρ)

/-- A specified finite action and the symmetrized primitive together
give a canonical quotient. -/
def record : Recording (inflate (D.signed x inj half) π) G :=
  ⟨ρ,action,scalar⟩

include cont lc in
theorem lc_record [Fintype ι] :
    LC₁ M (D.record x inj half π ρ action scalar).π :=
  Recording.lc_π _ lc (fun i g => (cont g).eventually (x.lc_global i _))
    (fun i j g => (cont g).eventually (D.lc_signed x inj half i j _))

theorem desc_symmetry : (D.record x inj half π ρ action scalar).descend.Symmetric :=
  Recording.preserves_symmetry _ (fun g => D.symmetric x inj half (π g))

theorem desc_x (g : Λ) (i : ι) :
    let m := D.record x inj half π ρ action scalar
    m.descend.x (m.π g) i = x.global (π g) i := rfl

theorem desc_action (g : Λ) :
    let m := D.record x inj half π ρ action scalar
    m.descend.L (m.π g) = L (π g) := rfl

theorem desc_scalar (g : Λ) :
    let m := D.record x inj half π ρ action scalar
    m.descend.χ (m.π g) = χ (π g) := rfl

theorem scalar_eq (φ : (D.record x inj half π ρ action scalar).Q →* R)
    (matchχ : ∀ g, χ (π g) = φ ((D.record x inj half π ρ action scalar).π g)) :
    (D.record x inj half π ρ action scalar).descend.χ = φ := by
  apply MonoidHom.ext
  intro q
  obtain ⟨g,rfl⟩ := (D.record x inj half π ρ action scalar).onto q
  exact matchχ g

include D cont lc action scalar inj half in
theorem finite_model [Finite G] [Finite W] [Finite R] [Fintype ι] :
    ∃ (b : Cochain f Γ ι) (m : Recording (inflate b π) G),
      b.L = L ∧ b.χ = χ ∧ b.x = x.global ∧ b.Symmetric ∧
      (∀ i j, LC₁ N (fun g => b.b g i j)) ∧
      Finite m.Q ∧ Function.Surjective m.π ∧ LC₁ M m.π ∧
      m.projected.comp m.π = ρ ∧ inflate m.descend m.π = inflate b π ∧
      m.descend.Symmetric ∧ Nat.card m.Q ≤ Nat.card G *
        (Nat.card W ^ Nat.card ι * Nat.card R ^ (Nat.card ι * Nat.card ι)) :=
  (D.cycles x).finite_model (A := places F) (D.fibre x) (D.positive x) inj half
    π cont ρ lc action scalar

end Recording

end Data

section Scalar

open ScalarRealization
variable {k : Type*} [Field k] [Algebra k R] [FiniteDimensional k R]
    (F : Diagram A L N O)
    {χ₀ : Γ →* k} (lc : LC₁ N χ₀)

def conditions : Conditions χ₀ N := ⟨F.mul,lc⟩

def localConditions (v : S) : Conditions (χ₀.comp ((places F).loc v)) ((places F).M v) :=
  ⟨F.local_mul v,fun g => (F.loc v g).eventually (lc _)⟩

omit [StarRing R] in
/-- Scalar localization over R follows from the residual kernel pairing
and the abelian containment theorem on the old global group. -/
theorem injective_of_containment [Finite k]
    (T : DirichletCharacters.Data (places F))
    (pt : LinearMap.ker (localization (places F) (conditions F lc) (localConditions F lc)) →ₗ[k]
      (characters k (places F) →ₗ[k] k))
    (nondeg : Function.Injective pt) (contain : T.AbelianContainment)
    (cyclo : ∀ g, χ g = algebraMap k R (χ₀ g)) :
    InjectiveH₂ (places F) χ := by
  have h := T.injective_of_containment (conditions F lc) (localConditions F lc) pt nondeg contain
  exact h.extend (Module.finBasis k R).equivFun χ (fun g r => by
    rw [cyclo,Algebra.smul_def])

end Scalar
end Selmer.OldContinuous

#print axioms Selmer.OldContinuous.Data.cycles
#print axioms Selmer.OldContinuous.Data.positive
#print axioms Selmer.OldContinuous.Data.signed
#print axioms Selmer.OldContinuous.Data.lc_record
#print axioms Selmer.OldContinuous.Data.finite_model
#print axioms Selmer.OldContinuous.injective_of_containment
