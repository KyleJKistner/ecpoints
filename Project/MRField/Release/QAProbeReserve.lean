import MRField.PadGood
import MRField.PadComparison
import MRField.Release.QAInterpPanel
import MRField.Reserve

/-! One finite enlargement of the reserve works at every prolongation.
The proof uses good reduction for the original abelian variety, before
selecting the twists or any of their points. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace QAProbe
open MRField MRField.Ambient QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Local NumberField Filter Finset
open scoped Classical

variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k)
  (p : ℕ) [hp : Fact p.Prime]

def goodAt (w : Site k) : Prop :=
  ∀ (q : Nat.Primes) (ρ : qbar →+* Qpbar q), finPlace (Arch.number k) ρ = w →
    ∀ g ∈ inertiaAt (Arch.number k) ρ, QAInterp.Quiet A p ((Arch.group k).symm g)

attribute [local instance] baseAlgebra

theorem cofinite_good : ∀ᶠ w in cofinite, goodAt A p w := by
  have hf : Tendsto (fun w : Site k => w.resPrime) cofinite cofinite :=
    fun _ hs => Set.Finite.preimage' hs fun q _ =>
      (FinPlace.finite_resPrime (Arch.number k) q.val).subset fun _ e => congrArg Subtype.val e
  have away : ∀ᶠ q : Nat.Primes in cofinite, ¬ q.val ∣ p := by
    apply eventually_cofinite.mpr
    simp only [not_not]
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    exact (Set.finite_Iic p).subset (by
      rintro _ ⟨r,hr,rfl⟩
      exact Nat.le_of_dvd hp.out.pos hr)
  filter_upwards [hf.eventually ((good A (embedding k)).and away)] with w hw
  intro q ρ he g hg
  have eq : w.resPrime = q := by rw [← he]; exact Subtype.ext (resPrime_finPlace _ _)
  rw [eq] at hw
  obtain ⟨e,hm⟩ := exists_match ρ
  exact global_good (embedding k) e A hw.1 hw.2 _
    (inertia_le_at e ρ k hm ⟨g,hg,rfl⟩)

def badPlaces : Finset (Site k) := (eventually_cofinite.mp (cofinite_good A p)).toFinset

theorem good_outside {S : Finset (Site k)} (hs : badPlaces A p ⊆ S) {w : Site k}
    (hw : w ∉ S) : goodAt A p w := by
  by_contra hn
  exact hw (hs ((eventually_cofinite.mp (cofinite_good A p)).mem_toFinset.mpr hn))

theorem good_marks (D : Marks k) {S : Finset (Site k)} (hs : badPlaces A p ⊆ S)
    {w : Site k} (hw : w ∉ S) : QAInterp.Quiet A p (D.τ w) := by
  have h := good_outside A p hs hw _ (D.emb w) (D.above w) _ (D.inside w)
  rwa [MulEquiv.symm_apply_apply] at h

theorem reserve_with_good {n : ℕ} (hn : n ≠ 0) (D : Finset (Site k)) :
    ∃ (S : Finset (Site k)) (u : Set Nat.Primes),
      D ⊆ S ∧ badPlaces A p ⊆ S ∧ Ray.Reserve n S u := by
  obtain ⟨S,u,h,r⟩ := Ray.reserve hn (D ∪ badPlaces A p)
  exact ⟨S,u,subset_union_left.trans h,subset_union_right.trans h,r⟩

end QAProbe
#print axioms QAProbe.cofinite_good
#print axioms QAProbe.good_outside
#print axioms QAProbe.good_marks
#print axioms QAProbe.reserve_with_good
