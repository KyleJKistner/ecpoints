import Selmer.PrimeAdvanceSearch

/-!
# From actual prime windows to a trial in an exposure

A position lists the marked primes of its prescribed width, before
recording the individual vector. The full list and pointwise readings
give the correct conditional cell and feasibility for every observed
vector. The trial identifies a successful active mark pointwise on the
whole pretrial history.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.PrimeWindow
open Fintype Selection Selection.Model Marked
open scoped Classical

variable {ι : Type} {X R : ι → Type} (v : ∀ i, X i → R i)

section Lists
variable {i : ι} {G M A B Y : Type} [Group G] [Group M] {p k : ℕ}
  (L : Model G M A B p k) (g : Y → G) (W : A → Prop)

structure Listing (i : ι) where
  point : X i → Y
  once : Function.Injective point
  width : ∀ y, (∃ x, point x = y) ↔ W (L.cl (L.r (g y)))
  read : R i ↪ Vec B p k
  labels : ∀ x, L.κ (g (point x)) = Multiplicative.ofAdd (read (v i x))

namespace Listing
variable {v L g W} (J : Listing v L g W i) (r : ∀ i, R i)

/-- Derived for the recorded vector. No bijection for a rare cell
needs to be supplied. -/
def cell : Exposure.Cell v r i ≃ Cell L g (J.read (r i)) W := by
  let f : Exposure.Cell v r i → Cell L g (J.read (r i)) W :=
    fun x => ⟨J.point x.val, (J.labels x.val).trans (by rw [x.property]),
      (J.width _).mp ⟨_,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · exact fun _ _ he => Subtype.ext (J.once (congrArg Subtype.val he))
  · rintro ⟨y,hy,hw⟩
    obtain ⟨x,rfl⟩ := (J.width _).mpr hw
    exact ⟨⟨x,J.read.injective (Multiplicative.ofAdd.injective
      ((J.labels x).symm.trans hy))⟩,rfl⟩

theorem point_cell (x : Exposure.Cell v r i) : (J.cell r x).val = J.point x.val := rfl

theorem feasible (x : Exposure.Sample v r) :
    ∃ s, L.condition (J.read (r i)) W s :=
  ⟨_, (J.cell r (x i)).property⟩

variable [Fintype Y] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]

def success (live : Y → Prop) (E : A → Prop) (x : X i) :=
  live (J.point x) ∧ E (L.cl (L.r (g (J.point x))))

theorem next {S : Finset ι} (hi : i ∉ S)
    (history : Exposure.Outcome v → Prop) (fixed : ∀ z, history z → z.1 = r)
    (past : ∀ b, Exposure.Past S (fun x => history ⟨r,b,x⟩))
    (live : Y → Prop) (E : A → Prop) :
    Support.mass (Exposure.weight v) (fun z => history z ∧ J.success live E (z.2.2 i).val) =
      Support.mass (Exposure.weight v) history *
        Exposure.uniform (fun y : Cell L g (J.read (r i)) W => value L g live (hit E) y.val) := by
  unfold Support.mass
  refine Eq.trans ?_ ((Exposure.history_mass v hi r history fixed past (J.success live E)).trans ?_)
  · apply Fintype.sum_congr
    intro z
    dsimp only
    split_ifs <;> rfl
  rw [← Exposure.uniform_equiv (J.cell r)]
  apply congrArg (fun t => _ * t)
  apply congrArg Exposure.uniform
  funext x
  rw [J.point_cell]
  unfold success value hit
  split_ifs <;> first | rfl | tauto

end Listing
end Lists

def law [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] :
    Trials.Law (Exposure.Outcome v) :=
  ⟨Exposure.weight v,Exposure.weight_nonneg v,Exposure.weight_le_one v⟩

variable {U : Type} {good : ℕ → Prop} {F : Support.BadFields U good}
  {T m r D Q d c J b b₀ l Y₀ N : ℕ} {ε K : ℚ}
  {a a' : Finset ℕ}

/-- A witness for a particular history. Its group, window and target
can vary between histories. It contains only raw estimates, no
conditional success bound. -/
inductive Tested (F : Support.BadFields U good) (T m r D Q d c J b b₀ : ℕ)
    (Y₀ N : ℕ) (a a' : Finset ℕ)
    (history accept : Exposure.Outcome v → Prop) : Prop where
  | step {O P : Finset ℕ} (ho : O ⊆ a) (hp : P ⊆ a ∪ a')
      {G M A B X₀ Y Z k₀ : Type} {p k : ℕ}
      [Fintype G] [Fintype M] [Fintype A] [Fintype B] [DecidableEq B]
      [Group G] [Group M] [NeZero p] [Fintype X₀] [Fintype Y] [Fintype Z] [Field k₀]
      (L : Model G M A B p k) (ρ : M →* Scalar.Plane k₀)
      (g : Y → G) (live : Y → Prop) (W E : A → Prop)
      (H : ℚ) (fields : Fields F P B p k)
      (window : Window X₀ Y Z T m d c J b H P live)
      (degree : card M ≤ D) (q : p^k ≤ Q) (onto : Function.Surjective L.r)
      (surj : Function.Surjective L.cl) (classes : Atoms.ClassLabel L.cl)
      (odd : Odd p) (char : (p : k₀) = 0) (full : Scalar.Full ρ) (special : Scalar.Special ρ)
      (ker : ∀ s, ρ s = 1 → ∃ n : ℕ, s ^ (p ^ n) = 1)
      (raw : RawEstimates L X₀ Z g live fields Y₀ N D Q (H / Rates.scale m T))
      (i : ι) (marks : Listing v L g W i)
      (S : Finset ι) (hi : i ∉ S) (x : Exposure.Outcome v)
      (fixed : ∀ z, history z → z.1 = x.1)
      (past : ∀ h, Exposure.Past S (fun y => history ⟨x.1,h,y⟩))
      (success : ∀ z, history z → marks.success live E (z.2.2 i).val → accept z)
      (possible : ∃ s, L.condition (marks.read (x.1 i)) (fun y => W y ∧ E y) s)
      (cost : Controlled L O T b₀ m r (marks.read (x.1 i)) W)

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]

theorem tested_lower {history accept : Exposure.Outcome v → Prop}
    (test : Tested v F T m r D Q d c J b b₀ Y₀ N a a' history accept)
    (safe : ¬Fails F T m r D Q d c J b b₀ l ε K Y₀ N a a') :
    (1 / (2 * (D : ℚ))) * (law v).mass history ≤
      (law v).mass (fun z => history z ∧ accept z) := by
  cases test with
  | @step O P ho hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L ρ g live W E H fields window degree q onto surj classes odd char full special
      ker raw i marks S hi x fixed past success possible cost =>
    have ok : AtSupport F T m r D Q d c J b b₀ l ε K Y₀ N O P := by
      apply Classical.byContradiction
      intro h
      exact safe ⟨O,ho,P,hp,h⟩
    have result := ok L ρ g live _ W H fields window degree q onto surj classes odd char
      full special ker raw (marks.feasible x.1 x.2.1) cost
    refine le_trans ?_ ((law v).mono (A := fun z => history z ∧
      marks.success live E (z.2.2 i).val) (fun z hz => ⟨hz.1,success z hz.1 hz.2⟩))
    change _ ≤ Support.mass (Exposure.weight v) _
    rw [marks.next x.1 hi history fixed past live E, mul_comm]
    exact mul_le_mul_of_nonneg_left (result.2.2 E possible).le ((law v).mass_nonneg history)

end Selmer.PrimeWindow
#print axioms Selmer.PrimeWindow.Listing.cell
#print axioms Selmer.PrimeWindow.Listing.next
#print axioms Selmer.PrimeWindow.tested_lower
