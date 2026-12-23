import MRField.Release.QAInterpInclusionScale
import MRField.Release.QACornerProjected

/-! At a finite place outside the grid, a crossed cocycle vanishing
on inertia belongs to the projected Kummer test. Its Frobenius value
is removed by one boundary in the projected discrete module. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 8400
namespace QAInterp.Mixed
open MRField Orbit SAV MRScout.Lattice
open OAI.NumberTheory.Transcendence Arith Arith.Local
open scoped Classical
variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
    {p t b : ℕ} [hp : Fact p.Prime]
    (φ : SAV.GK k →* Indices p t) (hc : IsLocallyConstant φ)
    {N : Type} [AddCommGroup N] {E : AddMonoid.End N}
    {β : DiscreteAction (SAV.GK k) N}
    (s : Scale (Primary.operator p (Change.D A p t k)) E b)
    (act : Carries s (Primary.action p (Change.model A φ hc)) β)
local notation "ram" => ramified p t (pointAction A k) φ hc
local notation "X" => QADuality.Tors A p t k
local notation "op" => Primary.operator p (Change.D A p t k)

include act

theorem boundary (i : QACorner.Point) (y : N) :
    β.boundary y ∘ QACorner.Point.map k i ∈ (QACorner.Kummer.projected A φ hc s i).test := by
  obtain ⟨x,rfl⟩ := s.onto y
  let τ := QACorner.Point.map k i
  let z := (Primary.action p (Change.model A φ hc)).boundary x ∘ τ
  obtain ⟨n,kx⟩ := Primary.exhausts ram x
  have kill (g) : (op^n) (z g) = 0 := by
    change (op^n) ((Primary.action p (Change.model A φ hc)).boundary x (τ g)) = 0
    rw [← DiscreteAction.boundary_map _ ((Primary.stable p (ram).stable).pow n),
      kx,DiscreteAction.boundary,map_zero,sub_zero]
  exact ((QACorner.Kummer.original A φ hc i).push_mem s.out s.forward).mpr
    ⟨n,z,QACorner.Kummer.of_allowed A φ hc i (Change.d_allowed A φ hc ⟨x.val,rfl⟩),
      kill,fun g => act.out_boundary x (τ g)⟩

theorem solve (g : SAV.GK k)
    (bound : (fixedPoints A p (g ^ (p^(t+1)))).Finite) (z : N) :
    ∃ y, β.boundary y g = z := by
  obtain ⟨x,rfl⟩ := s.onto z
  obtain ⟨n,hn⟩ := primary_power ram x
  obtain ⟨m,y,hy,e⟩ := frob_solve A hc g bound x.val (n := n) hn
  let u : X := ⟨y,AddCommGroup.mem_primaryComponent.mpr ⟨m,hy⟩⟩
  exact ⟨s.out u,(act.out_boundary u g).symm.trans (congrArg s.out (Subtype.ext e))⟩

omit [NumberField k] in
theorem fixed (g : SAV.GK k) (good : Quiet A p g) (triv : φ g = 1) (y : N) :
    β.act g y = y := by
  obtain ⟨x,rfl⟩ := s.onto y
  obtain ⟨m,hm⟩ := AddCommGroup.mem_primaryComponent.mp x.property
  exact (act.out g x).symm.trans
    (congrArg s.out (Subtype.ext (good_fixed A hc good triv hm)))

variable (w : Site k)
local notation "ι" => pointAt w
local notation "H" => localGal (Arch.number k) (pointAt w)
local notation "τ" => QACorner.localMap (k := k) (pointAt w)
local notation "M₀" => tameMarks k

theorem unramified (hw : w ∉ exceptions A p)
    (triv : ∀ g : H, g.val ∈ Arith.Local.inertia w.resPrime.val → φ (τ g) = 1)
    {z : SAV.GK k → N} (hz : β.crossed z)
    (quiet : ∀ g : H, g.val ∈ Arith.Local.inertia w.resPrime.val → z (τ g) = 0) :
    z ∘ τ ∈ (QACorner.Kummer.projected A φ hc s (QACorner.standard w)).test := by
  have bound := good_frob A hw ((M₀).emb w) _ (pow_ne_zero (t+1) hp.out.ne_zero)
  obtain ⟨y,e⟩ := solve A φ hc s act (frob M₀ w) bound (z (frob M₀ w))
  have h : β.crossed (z - β.boundary y) := β.cycles.sub_mem hz (β.boundary_crossed y)
  have hi : Ambient.inertiaRegion ((M₀).emb w) k ≤ zeroGroup h := by
    rw [tameMarks_emb]
    rintro _ ⟨u,⟨g,hg,rfl⟩,rfl⟩
    have good : Quiet A p (τ g) := safe_out A (fun h => hw (contains_bad A p h)) ι _
      (by
        change Arch.group k ((Arch.group k).symm (resK (Arch.number k) ι g)) ∈ _
        rw [MulEquiv.apply_symm_apply]
        exact ⟨g,hg,rfl⟩)
    change z (τ g) - β.boundary y (τ g) = 0
    rw [quiet g hg,DiscreteAction.boundary,fixed A φ hc s act _ good (triv g hg),sub_self,sub_self]
  have hf : frob M₀ w ∈ zeroGroup h := sub_eq_zero.mpr e.symm
  have eq : z ∘ τ = β.boundary y ∘ τ := by
    funext g
    apply sub_eq_zero.mp
    apply full_dec _ (h.1.isClosed_fiber 0) hi hf (τ g)
    unfold dec
    rw [tameMarks_emb]
    change Arch.group k ((Arch.group k).symm (resK (Arch.number k) ι g)) ∈ decompAt (Arch.number k) ι
    rw [MulEquiv.apply_symm_apply]
    exact ⟨g,rfl⟩
  rw [eq]
  exact boundary A φ hc s act (QACorner.standard w) y

end QAInterp.Mixed
#print axioms QAInterp.Mixed.boundary
#print axioms QAInterp.Mixed.solve
#print axioms QAInterp.Mixed.fixed
#print axioms QAInterp.Mixed.unramified
