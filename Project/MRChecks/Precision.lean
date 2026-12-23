import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.Choose

/-!
# Passing over a gap in the elementary divisors

Write the divisible group with its chosen uniformizer as M, with
surjective scalar action by π. An entry of length some d is killed
by π^d. An entry of length none is an entire copy of M.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Precision

variable {ι R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def Allowed (π : R) (d : Option ℕ) (x : M) : Prop :=
  ∀ m : ℕ, d = some m → π^m • x = 0

def Gap (lengths : ι → Option ℕ) (b N : ℕ) : Prop :=
  ∀ i m, lengths i = some m → m ≤ b ∨ N ≤ m

def AtLevel (π : R) (lengths : ι → Option ℕ) (n : ℕ) (x : ι → M) : Prop :=
  ∀ i, Allowed π (lengths i) (x i) ∧ π^n • x i = 0

theorem killed_above (π : R) {x : M} {m b : ℕ} (hm : π^m • x = 0) (h : m ≤ b) :
    π^b • x = 0 := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_smul, hm, smul_zero]

theorem divide_pow (π : R) (surj : Function.Surjective (fun x : M => π • x))
    (d : ℕ) (x : M) : ∃ y : M, π^d • y = x := by
  induction d generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ d ih =>
    obtain ⟨z,hz⟩ := surj x
    obtain ⟨y,hy⟩ := ih z
    exact ⟨y, by rw [pow_succ', mul_smul, hy]; exact hz⟩

/-- A gap anywhere between b and N gives the asserted change of precision
for arbitrary multiplicities, including free factors of the compact dual. -/
theorem coordinate_lift (π : R) (surj : Function.Surjective (fun x : M => π • x))
    {lengths : ι → Option ℕ} {n b N : ℕ} (gap : Gap lengths b N)
    (hb : b ≤ n) (hn : n ≤ N) (x : ι → M) (hx : AtLevel π lengths n x) :
    ∃ y : ι → M, AtLevel π lengths N y ∧ π^(N-(n-b)) • y = π^b • x := by
  have claim (i : ι) : ∃ t : M, (Allowed π (lengths i) t ∧ π^N • t = 0) ∧
      π^(N-(n-b)) • t = π^b • x i := by
    obtain ⟨allow,h⟩ := hx i
    by_cases small : ∃ m ≤ b, lengths i = some m
    · obtain ⟨m,hm,he⟩ := small
      exact ⟨0, ⟨fun _ _ => smul_zero _, smul_zero _⟩,
        by rw [killed_above π (allow m he) hm, smul_zero]⟩
    · obtain ⟨t,ht⟩ := divide_pow π surj (N-n) (x i)
      have top : π^N • t = 0 := by
        rw [← Nat.add_sub_of_le hn, pow_add, mul_smul, ht, h]
      refine ⟨t, ⟨?_, top⟩, ?_⟩
      · intro m e
        exact killed_above π top ((gap i m e).resolve_left (fun h' => small ⟨m,h',e⟩))
      · rw [show N-(n-b) = b+(N-n) by omega, pow_add, mul_smul, ht]
  choose y hy using claim
  exact ⟨y,fun i => (hy i).1,funext fun i => (hy i).2⟩

section exact

variable {Low Mid High : Type} [AddCommGroup Low] [AddCommGroup Mid] [AddCommGroup High]

/-- Exact-sequence step. Only the low kernel must be covered.
The three groups may also consist of representatives if the kernel
condition includes coboundaries. -/
theorem exact_lift (π : R) (surj : Function.Surjective (fun x : M => π • x))
    {lengths : ι → Option ℕ} {n b N : ℕ} (gap : Gap lengths b N)
    (hb : b ≤ n) (hn : n ≤ N)
    (low : Low →+ ι → M) (mid : Mid →+ ι → M) (high : High →+ ι → M)
    (forget : Mid →+ Low) (reduce : High →+ Low)
    (imageM : ∀ a, AtLevel π lengths n (mid a))
    (ontoH : ∀ y, AtLevel π lengths N y → ∃ a, high a = y)
    (cmpM : ∀ a, low (forget a) = π^b • mid a)
    (cmpH : ∀ a, low (reduce a) = π^(N-(n-b)) • high a)
    (kernel : ∀ c, low c = 0 → ∃ d, reduce d = c) (a : Mid) :
    ∃ d : High, reduce d = forget a := by
  obtain ⟨y,hy,h⟩ := coordinate_lift π surj gap hb hn (mid a) (imageM a)
  obtain ⟨u,hu⟩ := ontoH y hy
  obtain ⟨v,hv⟩ := kernel (forget a - reduce u) (by rw [map_sub,cmpM,cmpH,hu,h,sub_self])
  exact ⟨v+u,by rw [map_add,hv,sub_add_cancel]⟩

end exact

/-- Pointwise loss when restricting an approximation to a smaller lattice. -/
theorem lower_lattice (π : R) (P : Submodule R M) {l q : ℕ}
    (inside : ∀ z : M, π^l • z ∈ P) (enough : l ≤ q)
    (x y : M) (hx : x ∈ P) (close : ∃ z : M, y - x = π^q • z) :
    y ∈ P ∧ ∃ z ∈ P, y - x = π^(q-l) • z := by
  obtain ⟨z,hz⟩ := close
  have e : y - x = π^(q-l) • (π^l • z) := by
    rw [hz, ← mul_smul, ← pow_add, Nat.sub_add_cancel enough]
  refine ⟨?_, π^l • z, inside z, e⟩
  have h : y - x ∈ P := by rw [e]; exact P.smul_mem _ (inside z)
  simpa only [sub_add_cancel] using P.add_mem h hx

end MRChecks.Precision
#print axioms MRChecks.Precision.exact_lift
#print axioms MRChecks.Precision.lower_lattice
