import MRField.Release.QAInterpWorkingFirst

/-! On the changed lattice every coboundary passes the projected local
test and the Frobenius difference is onto at good unramified places. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 9100
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField Orbit SAV MRChecks.Power MRScout.Lattice
open scoped Classical

theorem primary_power {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {α : DiscreteAction G M} {D : AddMonoid.End M} {p e : ℕ} (r : Ramified α D p e)
    (x : AddCommGroup.primaryComponent M p) : ∃ n, (D^n) x.val = 0 := by
  obtain ⟨n,hn⟩ := AddCommGroup.mem_primaryComponent.mp x.property
  obtain ⟨u,_,_,h⟩ := r.units
  have eq : D^e = (u⁻¹).val * (p : AddMonoid.End M) := by
    rw [(Nat.cast_commute p _).symm.eq,← h,mul_assoc,Units.mul_inv,mul_one]
  refine ⟨e*n,?_⟩
  rw [pow_mul,eq,(Nat.cast_commute p _).symm.mul_pow,← Nat.cast_pow,end_mul]
  exact (congrArg ((u⁻¹).val ^ n) hn).trans (map_zero _)

namespace Working
variable {k : Type} [Field k] [NumberField k] {A : AbVar k} {p t : ℕ}
    [hp : Fact p.Prime] {P : QADuality.Piece A p t} (L : Working P)
    (φ : GK k →* Indices p t) (hc : IsLocallyConstant φ)
local notation "π" => Coeff.pi p t
local notation "β" => L.action φ hc
local notation "α" => Change.model A φ hc
local notation "ram" => ramified p t (pointAction A k) φ hc
local notation "X" => QADuality.Tors A p t k
local notation "E" => QADuality.param A p t k

abbrev scale := P.proj.scale.comp L.index.scale

theorem scale_action : Carries L.scale (Primary.action p α) β :=
  (P.carries φ hc).comp (L.carries φ hc)

theorem full_boundary (y : L.index.space) (i : QACorner.Point) :
    (β).boundary y ∘ QACorner.Point.map k i ∈ (L.localRule φ hc i).test := by
  obtain ⟨x,rfl⟩ := L.scale.onto y
  let τ := QACorner.Point.map k i
  let z : QACorner.Point.group k i → X := (Primary.action p α).boundary x ∘ τ
  obtain ⟨n,hn⟩ := primary_power ram x
  have kx : (E^n) x = 0 := (Primary.killed p).mpr hn
  have kill (g) : (E^n) (z g) = 0 := by
    change (E^n) ((Primary.action p α).boundary x (τ g)) = 0
    rw [← DiscreteAction.boundary_map _ ((Primary.stable p (ram).stable).pow n),
      kx,DiscreteAction.boundary,map_zero,sub_zero]
  have e : (β).boundary (L.scale.out x) ∘ τ = L.scale.out ∘ z :=
    funext fun g => ((L.scale_action φ hc).out_boundary x (τ g)).symm
  rw [e]
  exact (QACorner.Kummer.rule A φ hc i).through_mem ram P.proj.scale L.index.proj
    L.index.map_parameter (x := z)
    (QACorner.Kummer.of_allowed A φ hc i (Change.d_allowed A φ hc ⟨x.val,rfl⟩)) kill

theorem frob_onto (g : GK k)
    (bound : (fixedPoints A p (g ^ (p^(t+1)))).Finite)
    (z : L.index.space) : ∃ y, (β).boundary y g = z := by
  obtain ⟨x,rfl⟩ := L.scale.onto z
  obtain ⟨n,hn⟩ := primary_power ram x
  obtain ⟨m,y,hy,e⟩ := frob_solve A hc g bound x.val (n := n) hn
  let u : X := ⟨y,AddCommGroup.mem_primaryComponent.mpr ⟨m,hy⟩⟩
  exact ⟨L.scale.out u,((L.scale_action φ hc).out_boundary u g).symm.trans
    (congrArg L.scale.out (Subtype.ext e))⟩

theorem inertia_fixed (g : GK k) (good : Quiet A p g) (triv : φ g = 1) (y : L.index.space) :
    (β).act g y = y := by
  obtain ⟨x,rfl⟩ := L.scale.onto y
  obtain ⟨m,hm⟩ := AddCommGroup.mem_primaryComponent.mp x.property
  exact ((L.scale_action φ hc).out g x).symm.trans
    (congrArg L.scale.out (Subtype.ext (good_fixed A hc good triv hm)))

end Working
end QAInterp
#print axioms QAInterp.primary_power
#print axioms QAInterp.Working.scale_action
#print axioms QAInterp.Working.full_boundary
#print axioms QAInterp.Working.frob_onto
#print axioms QAInterp.Working.inertia_fixed
