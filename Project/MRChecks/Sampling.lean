import MRChecks.Fresh
import MRChecks.Masked

/-!
# Transferring joint Frobenius permutations to the doubled finite trial

An observation either falls outside the usable histories, or gives a
history together with its actual Frobenius element. The law on the latter
set is close in total mass discrepancy to the group law, before imposing
any additional test. We allow signed weights on the other readings.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Sampling

open Finset MRChecks.Masked MRChecks.Box MRChecks.Translation
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

structure Law (p : ℕ) [Fact p.Prime] where
  Ω : Type
  [finite : Fintype Ω]
  label : Ω → ZMod p
  prob : Ω → ℝ
  score : Ω → ℝ
  bounded : ∀ s, |score s| ≤ 1
  shift : ∀ a : ZMod p, ∃ e : Ω ≃ Ω,
    ∀ s, label (e s) = label s + a ∧ score (e s) = score s ∧ prob (e s) = prob s
attribute [instance] Law.finite

def model (L : Law p) : Fiber.Model p where
  Sample := L.Ω
  label := L.label
  weight := fun s => L.prob s * L.score s
  move := by
    intro a
    obtain ⟨e,h⟩ := L.shift a
    exact ⟨e,fun s => ⟨(h s).1,by rw [(h s).2.1,(h s).2.2]⟩⟩

/-- Histories may have different groups, different fiber sizes and
different weights. Probabilities of good histories are included here. -/
def mixture {I : Type} [Fintype I] (L : I → Law p) : Law p where
  Ω := (i : I) × (L i).Ω
  label := fun s => (L s.1).label s.2
  prob := fun s => (L s.1).prob s.2
  score := fun s => (L s.1).score s.2
  bounded := fun s => (L s.1).bounded s.2
  shift := by
    intro a
    choose e he using fun i => (L i).shift a
    refine ⟨Equiv.sigmaCongrRight e, ?_⟩
    rintro ⟨i,s⟩
    exact he i s

/-- Apply to the joint permutations with a common mass at every point
of the fiber. The signed score may use all but the chosen reading. -/
def group {Ω B D : Type} [Fintype Ω] [DecidableEq B] [DecidableEq D]
    (φ : Ω → B → D → ZMod p) (j : B) (k : D) (q : ℝ) (w : Ω → ℝ)
    (hw : ∀ s, |w s| ≤ 1)
    (other : ∀ u v, (∀ i t, (i,t) ≠ (j,k) → φ u i t = φ v i t) → w u = w v)
    (all : ∀ z, z ∈ translations φ) : Law p where
  Ω := Ω
  label := fun s => φ s j k
  prob := fun _ => q
  score := w
  bounded := hw
  shift := by
    intro a
    obtain ⟨e,he⟩ := (Fiber.from_grid φ j k w other all).move a
    exact ⟨e,fun s => ⟨(he s).1,(he s).2,rfl⟩⟩

abbrev Input (T : Trial p) := State T.I T.A

variable (T : Trial p) (L : Law p) [DecidableEq L.Ω]
    (read : Input T → Option L.Ω)

def frequency (s : L.Ω) := 𝔼 x, if read x = some s then (1:ℝ) else 0

def discard (x : Input T) := if read x = none then T.residual x else 0

/-- The discarded term uses its actual score. The frequent case in which
the old indicators vanish contributes nothing to this error. -/
structure Coupling (δ : ℝ) : Prop where
  mark : ∀ x s, read x = some s → T.label x = L.label s
  score : ∀ x s, read x = some s → T.residual x = L.score s
  bad : (𝔼 x, |discard T L read x|) ≤ δ
  total : (∑ s, |frequency T L read s - L.prob s|) ≤ δ

def term (a : ZMod p) (s : L.Ω) := if L.label s = a then L.score s else 0

variable {δ : ℝ} (h : Coupling T L read δ)

include h in
theorem expand (a : ZMod p) :
    marginal T a =
      (𝔼 x, if T.label x = a then discard T L read x else 0) +
        ∑ s, frequency T L read s * term L a s := by
  unfold marginal frequency
  simp_rw [Finset.expect_mul]
  rw [← Finset.expect_sum_comm,← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl ?_
  intro x _
  cases hx : read x with
  | none => simp [discard,hx]
  | some s =>
    rw [Finset.sum_eq_single s]
    · simp [discard,hx,h.mark _ _ hx,h.score _ _ hx,term]
    · intro j _ hn
      simp [Ne.symm hn]
    · simp

include h in
theorem close (a : ZMod p) :
    |marginal T a - Fiber.mass (model L) a| ≤ δ + δ := by
  rw [expand T L read h]
  have form : Fiber.mass (model L) a = ∑ s, L.prob s * term L a s := by
    unfold Fiber.mass
    simp [model,term,mul_ite]
    rfl
  rw [form,add_sub_assoc,← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · apply le_trans _ h.bad
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect ?_)
    intro x _
    split
    · exact le_rfl
    · simp
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans h.total)
    intro s _
    rw [← sub_mul,abs_mul]
    have ht : |term L a s| ≤ 1 := by
      unfold term
      split
      · exact L.bounded s
      · simp
    exact mul_le_of_le_one_right (abs_nonneg _) ht

/-- Quantifiers in conductor order. The doubled directions are fixed
first. Alphabet sizes, groups and history sets can grow with precision. -/
def attainable (p : ℕ) [Fact p.Prime] (x : ℝ) :=
  ∃ d : ℕ, 0 < d ∧ ∀ ε : ℝ, 0 < ε →
    ∃ (T : Trial p) (L : Law p), ∃ _d : DecidableEq L.Ω, ∃ read : Input T → Option L.Ω,
      T.dirs.length = d ∧ |x - correlation T| ≤ ε ∧ @Coupling p _ T L _d read ε

theorem trials {x : ℝ} (hyp : attainable p x) : approximated p x := by
  obtain ⟨d,hd,supply⟩ := hyp
  refine ⟨d,hd,fun ε hε => ?_⟩
  obtain ⟨t,l,dec,r,m,dist,data⟩ := supply (ε/2) (half_pos hε)
  let _ : DecidableEq l.Ω := dec
  refine ⟨t,model l,m,dist.trans (half_le_self hε.le),fun a => ?_⟩
  exact (close t l r data a).trans (le_of_eq (add_halves ε))

theorem zero {x : ℝ} (hyp : attainable p x) : x = 0 :=
  Masked.vanishes (trials hyp)


end MRChecks.Sampling
#print axioms MRChecks.Sampling.close
#print axioms MRChecks.Sampling.trials
#print axioms MRChecks.Sampling.zero
