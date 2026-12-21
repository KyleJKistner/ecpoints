module
public import OAI.NumberTheory.Transcendence.Modularity.EC.Pairing
public import OAI.NumberTheory.Transcendence.Modularity.EC.WeilTheory
import all OAI.NumberTheory.Transcendence.Modularity.EC.WeilProof

/-!
# Evaluating translated chord quotients over an extension

Use the pinned proofs of base change of the Weil function and its
commutator, including their cofinite exceptional sets.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ECPoints.Theta
open OAI.NumberTheory.Transcendence Modularity EC EC.Pairing Filter

variable {K M : Type} [Field K] [Field M] {E : EC K}
  (n : ℕ) (A X : E.Pt)

def value (Z : E.Pt) : K :=
  E.weilFn n (A+X) (Z + -A) / E.weilFn n A (Z + -A)

theorem value_map (i : K →+* M) :
    ∀ᶠ Z : E.Pt in cofinite,
      value n (A.map i) (X.map i) (Z.map i) = i (value n A X Z) := by
  filter_upwards [(add_left_injective (-A)).tendsto_cofinite.eventually
    (eventually_cofinite_ne 0)] with Z h
  rw [value,value,← Pt.map_add,← Pt.map_neg,← Pt.map_add,
    EC.wf_map _ _ h,EC.wf_map _ _ h,map_div₀]

variable {n} [IsAlgClosed K]

theorem pair_is_weil (P Q : E.torsion n) {c : Kˣ}
    (h : E.IsWeil n P.val Q.val c) : (pair P Q).toMul = c := by
  let i := RingHom.id K
  have ht := (Pt.map_injective (E := E) i.injective).tendsto_cofinite.eventually (h i)
  obtain ⟨Z,hZ,he,hc⟩ := (ht.and ((EC.comm_map (n := n) P.val Q.val i).and (pair_value P Q))).exists
  apply Units.ext
  exact hc.symm.trans (he.symm.trans hZ)

end ECPoints.Theta
