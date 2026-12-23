import MRField.Release.QAInterpWorkingTorsion
import MRField.Release.QAInterpWorkingInertia
import MRField.Release.QAInterpAtMarks

/-! The projected local rules at arbitrary finite prolongations.
A first cocycle which is a coboundary on one decomposition group
satisfies the test at every prolongation over that prime. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 9100
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField Orbit MRChecks.Power
open OAI.NumberTheory.Transcendence Arith Arith.Local
open scoped Classical

variable {k : Type} [Field k] [NumberField k] (D : Marks k) (i : QACorner.Point)
local notation "τ" => QACorner.Point.map k i
local notation "w₀" => QACorner.Point.place k i

theorem local_factor : ∃ a : SAV.GK k, ∀ g, a * τ g * a⁻¹ ∈ dec D w₀ := by
  obtain ⟨a,ha⟩ := exists_conjFrob (ι := i.2) (D.above w₀).symm
  refine ⟨(Arch.group k).symm a,fun g => ?_⟩
  change Arch.group k ((Arch.group k).symm a *
      (Arch.group k).symm (resK (Arch.number k) i.2 g) * ((Arch.group k).symm a)⁻¹) ∈
        decompAt (Arch.number k) (D.emb w₀)
  rw [map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
  exact (ha.decomp _).mp ⟨g,rfl⟩

namespace Working
variable {A : SAV.AbVar k} {p t : ℕ} [hp : Fact p.Prime]
    {P : QADuality.Piece A p t} (L : Working P)
    {φ : SAV.GK k →* Indices p t} {hc : IsLocallyConstant φ}
    {z : SAV.GK k → L.index.space}
    (hz : (L.action φ hc).crossed z)
local notation "β" => L.action φ hc

include hz in
theorem by_boundary (hy : ∃ y, ∀ g ∈ dec D w₀, z g = (β).boundary y g) :
    z ∘ τ ∈ (L.localRule φ hc i).test := by
  obtain ⟨a,ha⟩ := local_factor D i
  obtain ⟨y,e⟩ := hy
  have eq : z ∘ τ = (β).boundary ((β).act a⁻¹ (y + z a)) ∘ τ :=
    funext fun g => conjugate β hz a (τ g) y (e _ (ha g))
  rw [eq]
  exact L.full_boundary φ hc _ i

include hz in
theorem by_zero (he : ∀ g ∈ dec D w₀, z g = 0) :
    z ∘ τ ∈ (L.localRule φ hc i).test := by
  refine L.by_boundary D i hz ⟨0,fun g hg => ?_⟩
  rw [he g hg,DiscreteAction.boundary,map_zero,sub_zero]

include hz in
theorem unramified_boundary {w : Site k}
    (safe : Safe A p w.resPrime)
    (bound : (fixedPoints A p ((frob D w) ^ (p^(t+1)))).Finite)
    (triv : Ambient.inertiaRegion (D.emb w) k ≤ φ.ker)
    (quiet : ∀ g ∈ Ambient.inertiaRegion (D.emb w) k, z g = 0) :
    ∃ y, ∀ g ∈ dec D w, z g = (β).boundary y g := by
  obtain ⟨y,e⟩ := L.frob_onto φ hc (frob D w) bound (z (frob D w))
  have hw : (β).crossed (z - (β).boundary y) :=
    (β).cycles.sub_mem hz ((β).boundary_crossed y)
  have hi : Ambient.inertiaRegion (D.emb w) k ≤ zeroGroup hw := by
    intro g hg
    have hq : Quiet A p g := by
      obtain ⟨u,hu,rfl⟩ := hg
      exact safe (D.emb w) ((Arch.group k).symm u) (by rwa [MulEquiv.apply_symm_apply])
    change z g - (β).boundary y g = 0
    rw [quiet g hg,DiscreteAction.boundary,L.inertia_fixed φ hc g hq (triv hg),sub_self,sub_self]
  have hf : frob D w ∈ zeroGroup hw := sub_eq_zero.mpr e.symm
  exact ⟨y,fun g hg => sub_eq_zero.mp (full_dec _ (hw.1.isClosed_fiber 0) hi hf g hg)⟩

theorem at_fixed (φ : SAV.GK k →* Indices p t) (hc : IsLocallyConstant φ)
    {W : Type} (places : W → Set (SAV.GK k)) (ψ : W → SAV.GK k → Indices p t)
    {x : SAV.GK k → L.space} (hx : x ∈ L.tests places ψ)
    (a : W) (loc : ∀ g, τ g ∈ places a) (eq : ∀ g, ψ a (τ g) = φ (τ g)) (n : ℕ) :
    (L.digits.value n ∘ x) ∘ τ ∈ (L.localRule φ hc i).test := by
  have h : (fun g => L.embed (x g)) ∈ conditions A places ψ := hx
  have pt : x ∘ τ ∈ localPoint L.embed τ φ := by
    intro b
    obtain ⟨y,hy⟩ := (h b).2 a
    exact ⟨y,fun g => by rw [← eq]; exact hy _ (loc g)⟩
  exact L.selected φ hc i pt n

end Working
end QAInterp
#print axioms QAInterp.local_factor
#print axioms QAInterp.Working.by_boundary
#print axioms QAInterp.Working.by_zero
#print axioms QAInterp.Working.unramified_boundary
#print axioms QAInterp.Working.at_fixed
