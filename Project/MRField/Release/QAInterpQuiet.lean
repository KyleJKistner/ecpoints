import MRField.Release.QAInterpInertia
import MRField.PadComparison
import MRField.PadGood

/-! Good inertia on the entire fixed complement.  The choice of the finite
exceptional set precedes the choice of the lifting rule, the panel and the
prolongations. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QAInterp
open MRField OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Local Filter
open scoped Classical

variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k)
    {p m : ℕ} [hp : Fact p.Prime]

def Safe (p : ℕ) (r : Nat.Primes) : Prop :=
  ∀ ι : qbar →+* Qpbar r.val, ∀ g : SAV.GK k,
    Arch.group k g ∈ inertiaAt (Arch.number k) ι → Quiet A p g

section

theorem eventually_safe (p : ℕ) [hp : Fact p.Prime] :
    ∀ᶠ r : Nat.Primes in cofinite, Safe A p r := by
  let _ : Algebra k ℂ := Ambient.baseAlgebra k
  have finite : {r : Nat.Primes | r.val ∣ p}.Finite :=
    (Set.finite_Iic p).preimage (f := fun r : Nat.Primes => r.val)
      Subtype.val_injective.injOn |>.subset fun _ h => Nat.le_of_dvd hp.out.pos h
  have tame : ∀ᶠ r : Nat.Primes in cofinite, ¬ r.val ∣ p :=
    eventually_cofinite.mpr (by simpa only [not_not] using finite)
  filter_upwards [Ambient.good A (Ambient.embedding k),tame] with r hr ht
  intro ι g hg
  obtain ⟨e,he⟩ := Ambient.exists_match ι
  have h : g ∈ Ambient.inertiaRegion ι k :=
    ⟨_,hg,(Arch.group k).symm_apply_apply g⟩
  exact Ambient.global_good (Ambient.embedding k) e A hr ht g
    (Ambient.inertia_le_at e ι k he h)

end

theorem finite_bad (p : ℕ) [Fact p.Prime] : {w : Site k | ¬Safe A p w.resPrime}.Finite := by
  have ht : Tendsto (fun w : Site k => w.resPrime) cofinite cofinite :=
    fun _ hs => Set.Finite.preimage' hs fun r _ =>
      (FinPlace.finite_resPrime (Arch.number k) r.val).subset fun _ h => congrArg Subtype.val h
  exact eventually_cofinite.mp (ht.eventually (eventually_safe A p))

def bad (p : ℕ) [Fact p.Prime] : Finset (Site k) := (finite_bad A p).toFinset

theorem safe_out {w : Site k} (hw : w ∉ bad A p) : Safe A p w.resPrime :=
  Classical.byContradiction (fun h => hw ((finite_bad A p).mem_toFinset.mpr h))

theorem quiet_out (D : Marks k) {w : Site k} (hw : w ∉ bad A p) :
    Quiet A p (D.τ w) :=
  safe_out A hw (D.emb w) _ (D.inside w)

theorem choose_setup {K : IntermediateField ℚ ℂ} [NumberField K]
    (h : Arch.number k ≤ K) [(GKrel (Arch.number k) K).Normal] (p m : ℕ) [Fact p.Prime]
    (extra : Finset (Site k)) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (hl : Arch.number k ≤ L)
      (s : Auxiliary.Setup hl (p^(m+1))), K ≤ L ∧ extra ⊆ s.S ∧ bad A p ⊆ s.S := by
  obtain ⟨L,hL,hl,s,e,sub⟩ := Auxiliary.chosen h (p^(m+1)) (extra ∪ bad A p)
  exact ⟨L,hL,hl,s,e,Finset.subset_union_left.trans sub,Finset.subset_union_right.trans sub⟩

open Primes Auxiliary Primes.Cells Sampling
variable {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  {s : Setup h (p^(m+1))} {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J l t : ℕ}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (D : Marks k) (F : r.Panel e.event)

theorem panel_quiet (reserve : bad A p ⊆ s.S) :
    ∀ w ∉ fixed F, Quiet A p (D.τ w) :=
  fun _ hw => quiet_out A D fun hbad => hw (.inl (reserve hbad))

end QAInterp
#print axioms QAInterp.eventually_safe
#print axioms QAInterp.finite_bad
#print axioms QAInterp.choose_setup
#print axioms QAInterp.panel_quiet
