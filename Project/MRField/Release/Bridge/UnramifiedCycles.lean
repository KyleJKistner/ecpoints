import OAI.NumberTheory.Transcendence.Arith.Local.Degree

/- Extracted from ecpoints Bridge/UnramifiedCycles.lean. Only the profinite
degree splitting is used by ProcyclicUnramified and its dependencies. -/
noncomputable section
set_option autoImplicit false
namespace ECPoints.Local.Unramified
open OAI.NumberTheory.Transcendence

variable {G : Type} [Group G] [TopologicalSpace G] {I : Subgroup G} {F : G}

/-- A degree homomorphism with prescribed kernel and arithmetic Frobenius lift. -/
structure Degree (I : Subgroup G) (F : G) where
  d : G →* Multiplicative ZHat
  cont : Continuous d
  ker : d.ker = I
  frob : d F = Multiplicative.ofAdd 1

namespace Degree

theorem trivial (D : Degree I F) {i : G} : D.d i = 1 ↔ i ∈ I := by
  rw [← MonoidHom.mem_ker, D.ker]

theorem conj (D : Degree I F) (g i : G) (hi : i ∈ I) : g⁻¹ * i * g ∈ I := by
  rw [← D.trivial, map_mul, map_mul, map_inv, D.trivial.mpr hi, mul_one, inv_mul_cancel]

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem section_apply (D : Degree I F) (z : ZHat) :
    D.d (ZHat.pow F z) = Multiplicative.ofAdd z := by
  have hc : Continuous (fun a : ZHat => ZHat.pow F a) :=
    ZHat.continuous_pow.comp (continuous_const.prodMk continuous_id')
  refine ZHat.denseRange_natCast.induction_on z
    (isClosed_eq (D.cont.comp hc) continuous_ofAdd) ?_
  intro n
  rw [ZHat.pow_natCast, map_pow, D.frob, ← ofAdd_nsmul]
  simp

end Degree
end ECPoints.Local.Unramified
