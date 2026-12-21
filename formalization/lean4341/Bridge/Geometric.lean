import OAI.NumberTheory.ShaAV.Pow.Points
import OAI.NumberTheory.ShaAV.Statement.H1

/-!
# Geometric point input for TateData

Use the point group of the actual scheme over an algebraic closure.
The orbit equation below matches the neighbourhood-filter definition of LC₁.
-/
noncomputable section
set_option autoImplicit false
namespace ECPoints.Bridge
open SAV Filter Topology
variable {k : Type} [Field k] (A : AbVar k)
  (K : Type) [Field K] [Algebra k K]

abbrev Geo := A.Point (AlgebraicClosure K)

def action : GK K →* AddMonoid.End (Geo A K) where
  toFun := A.act
  map_one' := AddMonoidHom.ext A.act_one
  map_mul' σ τ := AddMonoidHom.ext (A.act_mul σ τ)

theorem orbit (P : Geo A K) (σ : GK K) :
    ∀ᶠ τ in 𝓝 σ, action A K τ P = action A K σ P :=
  (A.continuous_action P).eventually_eq σ

variable [CharZero k]

theorem divisible (p : ℕ) [hp : Fact p.Prime] (P : Geo A K) :
    ∃ Q : Geo A K, p • Q = P :=
  PowAPI.surj A (AlgebraicClosure K) hp.out.pos P

theorem finite_torsion {n : ℕ} (hn : 0 < n) :
    Finite (n : AddMonoid.End (Geo A K)).ker := by
  have h := PowAPI.finite A (AlgebraicClosure K) hn
  let _ : Finite {P : Geo A K // n • P = 0} := h.to_subtype
  exact Finite.of_injective
    (fun x : (n : AddMonoid.End (Geo A K)).ker => (⟨x.val,by
      have hx := AddMonoidHom.mem_ker.mp x.property
      exact (AddMonoid.End.natCast_apply n (x : Geo A K)).symm.trans hx⟩ :
        {P : Geo A K // n • P = 0})) (fun _ _ e => Subtype.ext (congrArg Subtype.val e))

end ECPoints.Bridge
#print axioms ECPoints.Bridge.orbit
#print axioms ECPoints.Bridge.divisible
#print axioms ECPoints.Bridge.finite_torsion
