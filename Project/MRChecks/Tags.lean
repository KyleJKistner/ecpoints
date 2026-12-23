import MRChecks.Transport
import MRChecks.Records
import MRChecks.Blocks

/-!
# The actual sigma fields of the array

Each basic record has a list of option tags. A generator of a proper
information field misses a displayed tag, and an intersection can
miss a different tag in each of its factors.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Tags
open Set Filter MeasureTheory MeasurableSpace MRChecks.Relabel MRChecks.Blocks
open scoped MeasureTheory

abbrev Vertex (ι : Type) := ι → ℕ
abbrev Perm (ι : Type) := Equiv.Perm (Tag ι)
abbrev Tests (ι Ω : Type) := Finset (Tag ι) → Set (Set Ω)
variable {ι Ω : Type}

def Directions (σ : Perm ι) : Prop := ∀ z, (σ z).1 = z.1

def move (σ : Perm ι) (x : Vertex ι) : Vertex ι := fun i => (σ (i,x i)).2

def Fixes (σ : Perm ι) (U : Finset (Tag ι)) : Prop := ∀ z ∈ U, σ z = z

theorem inverse {σ : Perm ι} (h : Directions σ) : Directions σ.symm := by
  intro z
  simpa using (h (σ.symm z)).symm

theorem tag {σ : Perm ι} (h : Directions σ) (x : Vertex ι) (i : ι) :
    (i,move σ x i) = σ (i,x i) := Prod.ext (h (i,x i)).symm rfl

theorem undo {σ : Perm ι} (h : Directions σ) (x : Vertex ι) :
    move σ.symm (move σ x) = x := by
  funext i
  change (σ.symm (i,move σ x i)).2 = x i
  rw [tag h x,σ.symm_apply_apply]

variable (C : Tests ι Ω) (x : Vertex ι) (D : Set ι)

inductive Piece : Set Ω → Prop where
  | all : Piece univ
  | atom (i : ι) (hi : i ∈ D) (I : Finset (Tag ι)) (off : (i,x i) ∉ I)
      (E : Set Ω) (he : E ∈ C I) : Piece E
  | inter (E A : Set Ω) (left : Piece E) (right : Piece A) : Piece (E ∩ A)

def groupPieces : Set (Set Ω) := {E | Piece C x D E}

abbrev info : MeasurableSpace Ω := generateFrom (groupPieces C x D)

theorem pi : IsPiSystem (groupPieces C x D) := by
  intro E he A ha _
  exact Piece.inter E A he ha

theorem basic {i : ι} (hi : i ∈ D) {I : Finset (Tag ι)} (off : (i,x i) ∉ I)
    {E : Set Ω} (he : E ∈ C I) : MeasurableSet[info C x D] E :=
  measurableSet_generateFrom (s := groupPieces C x D) (Piece.atom i hi I off E he)

theorem incl {D D' : Set ι} (h : D ⊆ D') : info C x D ≤ info C x D' := by
  apply generateFrom_le
  intro E he
  change Piece C x D E at he
  induction he with
  | all => exact .univ
  | atom i hi I off _ he => exact basic C x D' (h hi) off he
  | inter _ _ _ _ a b => exact a.inter b

variable [amb : MeasurableSpace Ω]

theorem bounded (gen : Generated (ambient := amb) C) : info C x D ≤ amb := by
  apply generateFrom_le
  intro E he
  change Piece C x D E at he
  induction he with
  | all => exact .univ
  | atom _ _ I _ E he => exact gen.basic I E he
  | inter _ _ _ _ a b => exact a.inter b

variable [DecidableEq ι]

omit amb in
theorem changed {σ : Perm ι} (h : Directions σ) (ρ : Ω → Ω)
    (law : ∀ I E, E ∈ C I → ρ ⁻¹' E ∈ C (I.image σ)) :
    Measurable[info C (move σ x) D,info C x D] ρ := by
  refine @measurable_generateFrom Ω Ω (info C (move σ x) D) (groupPieces C x D) ρ ?_
  intro E he
  change Piece C x D E at he
  induction he with
  | all => exact .univ
  | atom i hi I off E he =>
    apply basic C _ _ hi _ (law I E he)
    rw [tag h]
    intro hm
    obtain ⟨z,hz,e⟩ := Finset.mem_image.mp hm
    exact off (σ.injective e ▸ hz)
  | inter E A _ _ a b =>
    rw [preimage_inter]
    exact a.inter b

theorem permitted {keep : Finset (Tag ι)} {σ : Perm ι} (h : Permitted keep σ) :
    Directions σ ∧ Fixes σ keep := by
  induction h with
  | id => exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  | move σ _ i j hi hj eq ih =>
    constructor
    · intro z
      rw [Equiv.trans_apply,← ih.1 z]
      by_cases u : σ z = i
      · rw [u,Equiv.swap_apply_left,eq]
      by_cases v : σ z = j
      · rw [v,Equiv.swap_apply_right,eq]
      rw [Equiv.swap_apply_of_ne_of_ne u v]
    · intro z hz
      rw [Equiv.trans_apply,ih.2 z hz,Equiv.swap_apply_of_ne_of_ne]
      · exact fun e => hi (e ▸ hz)
      · exact fun e => hj (e ▸ hz)

structure Action (μ : Measure Ω) where
  act : Perm ι → Ω ≃ᵐ Ω
  pres : ∀ σ, Directions σ → MeasurePreserving (act σ) μ μ
  basic : ∀ σ, Directions σ → ∀ I E, E ∈ C I → act σ ⁻¹' E ∈ C (I.image σ)
  back : ∀ σ, Directions σ → ∀ I E, E ∈ C I → (act σ).symm ⁻¹' E ∈ C (I.image σ.symm)

variable (μ : Measure Ω) (A : Action C μ) (gen : Generated (ambient := amb) C)

include gen in
theorem transported {σ : Perm ι} (h : Directions σ) :
    Transport.Match (A.act σ) (info C x D) (info C (move σ x) D) := by
  refine ⟨bounded C x D gen,bounded C _ D gen,changed C _ _ h _ (A.basic _ h),?_⟩
  have v := changed C (move σ x) D (inverse h) (A.act σ).symm (A.back _ h)
  rwa [undo h] at v

abbrev chain {k : ℕ} (C : Tests (Fin k) Ω) (v : Vertex (Fin k)) (w : Order k) (j : ℕ) :=
  info C v (front w j)

end MRChecks.Tags
#print axioms MRChecks.Tags.transported
