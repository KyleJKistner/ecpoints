import MRField.Release.QACornerIntegral
import MRField.Release.QACornerSelected

/-!
# Proper vertices coming from division towers

The adjusted point is a boundary at every finite level, with an
explicit point. Thus it supplies exact proper differentials, continuity
and the chosen local test whenever the characters agree locally.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7900
namespace QACorner.Readings
open MRField MRField.Orbit MRChecks.Interpolation MRChecks.Action
variable {p a : ℕ} [Fact p.Prime] {U M G : Type} [AddCommGroup U] [AddCommGroup M]
    [Module (Coeff.O p a) U] [Group G] [TopologicalSpace G] {D : AddMonoid.End M}
    (q : Readings (Coeff.pi p a) U D) (ρ : DiscreteAction G M)
local notation "π" => Coeff.pi p a

def FromPoint (x : G → U) := ∀ n, ∃ y : M, ∀ g, q.value n (x g) = ρ.boundary y g

theorem shifted (L : ρ.stable D) (T : MRField.Division ρ D) (x : G → U)
    (read : ∀ n g, q.value n (x g) = T.z n g) (c : U) (B : G → U → U)
    (act : ∀ n g, q.value n (B g c) = ρ.act g (q.value n c)) :
    q.FromPoint ρ (fun g => π • x g - B g c + c) := by
  intro n
  refine ⟨D (T.y n) - q.value n c,fun g => ?_⟩
  rw [map_add,map_sub,q.step,read,act,MRField.Division.z,← ρ.boundary_map L]
  simp only [DiscreteAction.boundary,map_sub]
  abel

theorem point_continuous {x : G → U} (h : q.FromPoint ρ x) : x ∈ adic π G U := by
  intro n g
  obtain ⟨y,hy⟩ := h n
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (ρ.boundary_crossed y).1 g] with t ht
  exact (q.congr _ _ _).mp ((hy t).trans (ht.trans (hy g).symm))

theorem point_exact (sep : q.Separates) {x : G → U} (h : q.FromPoint ρ x)
    (B : G → U → U) (act : ∀ n g u, q.value n (B g u) = ρ.act g (q.value n u)) (g k : G) :
    B g (x k) - x (g*k) + x g = 0 := by
  apply sep
  intro n
  obtain ⟨y,hy⟩ := h n
  rw [map_add,map_sub,act,hy,hy,hy,map_zero,(ρ.boundary_crossed y).2]
  abel

variable {K : Type} [Field K] [NumberField K] (A : SAV.AbVar K)
    (φ ψ : SAV.GK K →* Indices p a) (hc : IsLocallyConstant φ) (hd : IsLocallyConstant ψ)
    (i : Point) (r : Readings (Coeff.pi p a) U (Change.D A p a K))
local notation "τ" => Point.map K i

theorem point_test {x : SAV.GK K → U} (h : r.FromPoint (Change.model A φ hc) x)
    (same : ∀ g, φ (τ g) = ψ (τ g)) :
    x ∘ τ ∈ r.condition (Kummer.rule A ψ hd i) := by
  intro n
  obtain ⟨y,hy⟩ := h n
  have eq : r.value n ∘ (x ∘ τ) = (Change.model A ψ hd).boundary y ∘ τ := by
    funext g
    rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,hy]
    unfold DiscreteAction.boundary
    congr 1
    apply Subtype.ext
    funext a
    rw [twist_apply,twist_apply,same]
  rw [eq]
  exact Kummer.of_allowed A ψ hd i (Change.d_allowed A ψ hd ⟨y,rfl⟩)

end QACorner.Readings
#print axioms QACorner.Readings.shifted
#print axioms QACorner.Readings.point_continuous
#print axioms QACorner.Readings.point_exact
#print axioms QACorner.Readings.point_test
