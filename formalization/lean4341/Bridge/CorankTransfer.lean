import OAI.NumberTheory.ShaAV
import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# Intermediates of any rank-stable pair of number fields

Point rank is monotone under field embeddings. Rank equality at two
endpoints controls every intermediate degree, without requiring a Galois
extension or surjectivity on integral points. The ordinary Selmer coranks
are compared simultaneously at every rational prime. Finiteness is stated
both for the full Tate–Shafarevich group and for every Kummer quotient.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ECPoints.CorankTransfer
open SAV

variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
  (K F : Type) [Field K] [Field F] [Algebra k K] [Algebra k F]
  [NumberField K] [NumberField F]

/-- No choice of Kummer map. -/
def Stable : Prop :=
  Module.rank ℤ (A.Point F) = Module.rank ℤ (A.Point K) ∧ Finite (A.Sha F) ∧
    ∀ (p : ℕ) [Fact p.Prime],
      Selmer.corank p (A.SelInf F p) = Selmer.corank p (A.SelInf K p) ∧
      ∀ κ, A.KummerFormula F p κ → Finite (A.SelInf F p ⧸ κ.range)

theorem of_rank (h : Module.rank ℤ (A.Point F) = Module.rank ℤ (A.Point K)) :
    Stable A K F := by
  let : ShaFinite := SAV.afterBaseChange
  refine ⟨h,ShaFinite.finite A F,?_⟩
  intro p _
  obtain ⟨_,_,⟨x,hx,_⟩,⟨ρ,hρ,_⟩,u⟩ := SAV.cor10 k A K p
  obtain ⟨_,_,⟨y,hy,_⟩,⟨σ,hσ,_⟩,v⟩ := SAV.cor10 k A F p
  refine ⟨?_,fun κ hκ => (v κ σ hκ hσ).2.2.1⟩
  rw [(v y σ hy hσ).2.2.2.1,(u x ρ hx hρ).2.2.2.1,h]

omit [NumberField k] [NumberField K] [NumberField F] in
theorem rank_mono (i : K →ₐ[k] F) :
    Module.rank ℤ (A.Point K) ≤ Module.rank ℤ (A.Point F) :=
  (A.map i).toIntLinearMap.rank_le_of_injective (A.map_injective i)

theorem rank_of_corank (p : ℕ) [Fact p.Prime]
    (h : Selmer.corank p (A.SelInf F p) = Selmer.corank p (A.SelInf K p)) :
    Module.rank ℤ (A.Point F) = Module.rank ℤ (A.Point K) := by
  obtain ⟨_,_,⟨x,hx,_⟩,⟨ρ,hρ,_⟩,u⟩ := SAV.cor10 k A K p
  obtain ⟨_,_,⟨y,hy,_⟩,⟨σ,hσ,_⟩,v⟩ := SAV.cor10 k A F p
  exact (v y σ hy hσ).2.2.2.1.symm.trans (h.trans (u x ρ hx hρ).2.2.2.1)

theorem stable_iff_corank (p : ℕ) [Fact p.Prime] :
    Stable A K F ↔ Selmer.corank p (A.SelInf F p) = Selmer.corank p (A.SelInf K p) :=
  ⟨fun h => (h.2.2 p).1,fun h => of_rank A K F (rank_of_corank A K F p h)⟩

omit [NumberField F] in
theorem intermediate (h : Module.rank ℤ (A.Point F) = Module.rank ℤ (A.Point K))
    (J : Type) [Field J] [NumberField J] [Algebra k J]
    (i : K →ₐ[k] J) (j : J →ₐ[k] F) :
    Stable A K J :=
  of_rank A K J (le_antisymm ((rank_mono A J F j).trans_eq h) (rank_mono A K J i))

theorem tower [Algebra K F] [IsScalarTower k K F]
    (h : Module.rank ℤ (A.Point F) = Module.rank ℤ (A.Point K))
    (J : IntermediateField K F) :
    Stable A K J :=
  intermediate A K F h J (IsScalarTower.toAlgHom k K J) (J.val.restrictScalars k)

theorem subfields {L : Type} [Field L] [Algebra k L]
    (B : IntermediateField k L) [NumberField B]
    (h : Module.rank ℤ (A.Point B) = Module.rank ℤ (A.Point k))
    (D : IntermediateField k L) [NumberField D] (le : D ≤ B) :
    Stable A k D :=
  intermediate A k B h D (IsScalarTower.toAlgHom k k D) (IntermediateField.inclusion le)

end ECPoints.CorankTransfer

#print axioms ECPoints.CorankTransfer.of_rank
#print axioms ECPoints.CorankTransfer.stable_iff_corank
#print axioms ECPoints.CorankTransfer.intermediate
#print axioms ECPoints.CorankTransfer.tower
#print axioms ECPoints.CorankTransfer.subfields
