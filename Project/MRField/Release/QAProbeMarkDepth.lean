import MRField.Release.QAProbeAtMark
import MRField.Release.QAProbeCancel

/-! The residual inertia coefficient at an endpoint, with the exact
loss in precision and no full rectangle assumption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 6200
namespace QAProbe
open MRField MRField.Sampling MRField.Orbit QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Interpolation MRChecks.Power
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l M : ℕ}

variable {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)

namespace Panel
variable (j : Fin l) (ht : t ≤ m) (side : Bool) (c₀ : Trace A p t)

variable (D : Marks k) {n d : ℕ} {i' : Fin l}

variable {V : Type} [AddCommGroup V] (L : Digit p t (MRField.Geom A) V)
  (anchor alt : F.Vertex) {B H : Finset (Fin l)}

/-- A normalized measurement only has to be taken at the two ends
of the one edge, and only at the end using the site in question. -/
theorem at_mark_zero (hs : badPlaces A p ⊆ s.S) (y : F.OptionAt i')
    {lists : Bool → Fin d → SAV.GK k}
    (colour : ∀ S ⊆ B, recordPair D F n lists (face F anchor alt S) =
      recordPair D F n lists anchor)
    (sub : H ⊆ B) (prec : #H + L.depth ≤ n+1)
    (old : F.prime (anchor i') = F.prime y → normAt F j ht side c₀ D anchor i' L.depth)
    (new : i' ∈ H → F.prime (alt i') = F.prime y →
      normAt F j ht side c₀ D (face F anchor alt {i'}) i' L.depth) :
    L.read (oldCoeff F j ht side c₀ anchor alt (Arch.group k (D.τ (F.prime y))) H) = 0 := by
  unfold oldCoeff
  rw [MulEquiv.symm_apply_apply]
  apply Digit.on_edges _ H L i'
  · intro S hS hs'
    let z := face F anchor alt S
    have hn : F.prime (z i') = F.prime y → normAt F j ht side c₀ D z i' L.depth := by
      by_cases hi : i' ∈ S
      · have he := Finset.Subset.antisymm hs' (singleton_subset_iff.mpr hi)
        change F.prime (face F anchor alt S i') = F.prime y →
          normAt F j ht side c₀ D (face F anchor alt S) i' L.depth
        rw [he]
        simpa only [face,mem_singleton,ite_true] using new (hS hi)
      have he : S = ∅ := eq_empty_of_forall_notMem fun j hj =>
        hi ((mem_singleton.mp (hs' hj)) ▸ hj)
      have ee : z = anchor := by funext a; simp [z,face,he]
      rw [ee]
      exact old
    by_cases hm : F.prime (z i') = F.prime y
    · rw [← hm]
      exact small_at F j ht side c₀ D hs z (hn hm)
    have eq := representative_zero F j ht side c₀ z (D.τ (F.prime y))
      (good_marks A p D hs (F.outside y)) (omitted_character F D z y hm)
    rw [eq]
    exact Submodule.zero_mem _
  intro a ha hne S hS
  apply weaken _ prec
  have he := (hS.trans (erase_subset a H)).trans sub
  exact edge_level F j ht side c₀ D hs
    ((colour _ (insert_subset (sub ha) he)).trans (colour _ he).symm)
    (by simp [face,hne.symm]) y

end Panel
end QAProbe
#print axioms QAProbe.Panel.at_mark_zero
