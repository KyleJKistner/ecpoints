import MRChecks.Interpolation

/-!
# Integral faces near a prime of the punctured box

M is the module of integral local cochains (before truncation). L and P
are the local conditions for the zero option and the one option. They
impose different actions on cochains in the same underlying module.
The common reduction of the two actions is used only in transversality.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Faces

open Finset MRChecks.Interpolation

variable {ι R M V : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V]

def Sat (π : R) (L : Submodule R M) :=
  ∀ (n : ℕ) (x : M), π^n • x ∈ L → x ∈ L

def Transverse (π : R) (L P : Submodule R M) :=
  ∀ x ∈ L, ∀ y : M, x + π • y ∈ P → ∃ w : M, x = π • w

/-- At a split ramified prime f is evaluation on tame inertia and E
reconstructs a finite cochain by taking the indicated rational boundary. -/
theorem transverse (π : R) (f : M →ₗ[R] V) (E : V →ₗ[R] M)
    (L P : Submodule R M) (zero : ∀ x ∈ L, f x = 0)
    (recov : ∀ x ∈ P, E (f x) = x) : Transverse π L P := by
  intro x hx y hy
  have a := recov _ hy
  rw [map_add, zero _ hx, zero_add, map_smul, map_smul] at a
  refine ⟨E (f y) - y, ?_⟩
  rw [smul_sub, a, add_sub_cancel_right]

theorem symmetry {π : R} {L P : Submodule R M} (h : Transverse π L P) :
    Transverse π P L := by
  intro x hx y hy
  obtain ⟨v,hv⟩ := h _ hy (-y) (by simpa using hx)
  exact ⟨v-y,by rw [smul_sub, ← hv, add_sub_cancel_right]⟩

theorem from_inertia (π : R) (f : M →ₗ[R] V) (E : V →ₗ[R] M)
    (n : ℕ) (x : M) (recov : E (f x) = x) (small : ∃ u, f x = π^n • u) :
    ∃ w, x = π^n • w := by
  obtain ⟨u,hu⟩ := small
  exact ⟨E u, by rw [← map_smul, ← hu, recov]⟩

theorem saturated {π : R} {L : Submodule R M} (sat : Sat π L)
    {X : Finset ι → M} {S : Finset ι}
    (all : ∀ T ⊆ S, eval π X T ∈ L) : X S ∈ L := by
  have step := proper π L X S (fun _ h => all _ (Finset.ssubset_iff_subset_ne.mp h).1)
  apply sat (#S)
  simpa only [sub_sub_cancel] using L.sub_mem (all _ (Finset.Subset.refl _)) step

/-- Evaluation minus the constant coefficient is divisible by π. -/
theorem remainder (π : R) (X : Finset ι → M) (S : Finset ι) :
    ∃ x, eval π X S = X ∅ + π • x := by
  classical
  refine ⟨∑ H ∈ S.powerset.erase ∅, π ^ (#H - 1) • X H, ?_⟩
  unfold eval
  rw [← add_sum_erase _ _ (mem_powerset.mpr (empty_subset S)), card_empty, pow_zero, one_smul,
    Finset.smul_sum]
  apply congrArg (X ∅ + ·)
  apply sum_congr rfl
  intro H hh
  have pos : 1 ≤ #H := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hh).1)
  rw [← mul_smul,← pow_succ',Nat.sub_add_cancel pos]

variable [DecidableEq ι]

structure Chart (π : R) (L P : Submodule R M) (X : Finset ι → M)
    (i : ι) (S : Finset ι) : Prop where
  lo : Sat π L
  hi : Sat π P
  trans : Transverse π L P
  out : i ∉ S
  many : S.Nonempty
  low : ∀ T ⊆ S, eval π X T ∈ L
  high : ∀ T ⊂ S, eval π X (insert i T) ∈ P
  missing : X (insert i S) = 0

variable {π : R} {L P : Submodule R M} {X : Finset ι → M} {i : ι} {S : Finset ι}
    (A : Chart π L P X i S)
include A

theorem lower {H : Finset ι} (h : H ⊆ S) : X H ∈ L :=
  saturated A.lo (fun _ u => A.low _ (u.trans h))

theorem small {H : Finset ι} (h : H ⊂ S) : ∃ w, X H = π • w := by
  have hh := (Finset.ssubset_iff_subset_ne.mp h).1
  apply A.trans _ (lower A hh) (X (insert i H))
  change active π i X H ∈ P
  apply saturated A.hi
  intro T u
  rw [← face π X i T (notMem_mono (u.trans hh) A.out)]
  exact A.high T (Finset.ssubset_of_subset_of_ssubset u h)

theorem base : ∃ w ∈ L, X ∅ = π • w := by
  obtain ⟨w,hw⟩ := small A (Finset.empty_ssubset.mpr A.many)
  have h := lower A (empty_subset S)
  rw [hw] at h
  exact ⟨w,A.lo 1 w (by simpa),hw⟩

theorem error (x : M) (hx : x ∈ P) :
    eval π X (insert i S) - x - π ^ #S • X S ∈ P := by
  rw [sub_right_comm]
  exact P.sub_mem (active_error π P X i S A.out A.missing A.high) hx

/-- A finite local lift close to the formal corner has a quotient by π.
Its reduction agrees with the singleton modulo a lower finite element.
No division or choice of a lift in the residue field is needed. -/
theorem divide (x : M) (close : ∃ w, x - eval π X (insert i S) = π^2 • w) :
    ∃ u ∈ L, ∃ v, x = π • (X {i} + u + π • v) := by
  obtain ⟨q,hq⟩ := close
  obtain ⟨b,_,hb⟩ := base A
  obtain ⟨a,ha⟩ := remainder π X S
  obtain ⟨t,ht⟩ := remainder π (fun H => X (insert i H)) S
  have up : eval π X (insert i S) =
      eval π X S + π • eval π (fun H => X (insert i H)) S := by
    rw [face π X i S A.out]
    simp only [eval,active,smul_add,sum_add_distrib,Finset.smul_sum]
    apply congrArg (_ + ·)
    exact sum_congr rfl (fun H _ => smul_comm _ _ _)
  have low : eval π X S = π • (b+a) := by rw [ha,hb,smul_add]
  have ins : b+a ∈ L := A.lo 1 _ (by rw [pow_one, ← low]; exact A.low S (Finset.Subset.refl S))
  refine ⟨b+a, ins, t+q, ?_⟩
  have e := sub_eq_iff_eq_add.mp hq
  rw [e,up,low,ht,pow_two,mul_smul]
  simp only [Finset.insert_empty,smul_add]
  abel

theorem normalized (inj : Function.Injective (fun t : M => π • t))
    (norm : ∃ w, eval π X {i} = π^2 • w) :
    ∃ u ∈ L, ∃ v, X {i} = u + π • v := by
  obtain ⟨t,ht⟩ := norm
  obtain ⟨w,hw,h⟩ := base A
  refine ⟨-w,L.neg_mem hw,t, ?_⟩
  have at_i : eval π X {i} = X ∅ + π • X {i} := by
    rw [show ({i} : Finset ι) = insert i ∅ by rfl,face π X i ∅ (notMem_empty i)]
    simp [eval,active]
  rw [at_i,h,pow_two,mul_smul, ← smul_add] at ht
  exact eq_neg_add_of_add_eq (inj ht)

end MRChecks.Faces
#print axioms MRChecks.Faces.divide
#print axioms MRChecks.Faces.normalized
