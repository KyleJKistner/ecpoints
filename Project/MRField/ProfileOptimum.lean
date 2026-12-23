import MRField.FixedProfiles

/-!
# Attaining an optimum with a uniform height bound

The loss is fixed before choosing any objective on local fixed counts.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 660000
namespace MRField.Isogeny
open MRField
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
  {ρ : DiscreteAction G M} {D : AddMonoid.End M}
  (hd : ρ.stable D) (n b : ℕ)

def basic (ρ : DiscreteAction G M) (D : AddMonoid.End M) : Kernel ρ D 0 :=
  ⟨⊥,bot_le,fun _ => bot_le,bot_le⟩

def Kernel.pad {l m : ℕ} (N : Kernel ρ D l) (h : l ≤ m) : Kernel ρ D m :=
  ⟨N.C,N.killed.trans (level.mono _ h),N.stable,N.step⟩

abbrev counts {l : ℕ} (N : Kernel ρ D l) (b : ℕ) := profile b (⟨l,N⟩ : Choices ρ D)

theorem pad_counts {l m : ℕ} (N : Kernel ρ D l) (h : l ≤ m) :
    counts (N.pad h) b = counts N b := rfl

theorem optimum [Finite D.ker] (hd : ρ.stable D) (hs : Function.Surjective D) :
    ∃ L, ∀ score : (Set G → ℕ) → ℤ, ∃ N : Kernel ρ D L,
      ∀ l (K : Kernel ρ D l), score (counts K b) ≤ score (counts N b) := by
  obtain ⟨s,hs⟩ := profiles b hd hs
  obtain ⟨i,hi,_⟩ := hs ⟨0,basic ρ D⟩
  let L : ℕ := s.sup Sigma.fst
  refine ⟨L,fun score => ?_⟩
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image s (fun t => score (profile b t)) ⟨i,hi⟩
  have h : j.1 ≤ L := Finset.le_sup (f := Sigma.fst) hj
  refine ⟨j.2.pad h,?_⟩
  intro l K
  rw [pad_counts]
  obtain ⟨u,hu,he⟩ := hs ⟨l,K⟩
  exact (congrArg score he).le.trans (hm u hu)

namespace Kernel
variable {l : ℕ} (N : Kernel ρ D l)

structure Subspace where
  H : AddSubgroup N.Space
  killed : H ≤ N.parameter.ker
  stable : ∀ g, H ≤ H.comap (N.action.act g)

def extend (U : N.Subspace) : Kernel ρ D (l+1) where
  C := U.H.comap N.q
  killed := by
    intro x hx
    rw [level.mem,pow_succ,end_mul]
    apply N.killed
    rw [← QuotientAddGroup.ker_mk' N.C]
    exact U.killed hx
  stable g := fun _ hx => U.stable g hx
  step := by
    intro x hx
    change N.q (D x) ∈ U.H
    rw [← N.forward,show N.parameter (N.q x) = 0 from U.killed hx]
    exact U.H.zero_mem

end Kernel
end MRField.Isogeny
#print axioms MRField.Isogeny.optimum
#print axioms MRField.Isogeny.Kernel.extend
