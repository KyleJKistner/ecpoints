import MRField.Release.QAInterpLatticeDigits
import MRField.Release.QACornerIntegral
import MRField.Release.QACornerTransfer

/-! Readings on the domain of an arbitrary injective lattice map.
This also handles the dual lattice after its prescribed rescaling. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 6400
namespace QAInterp.LatticeDigits
open MRField MRChecks.Power MRScout.Lattice
open scoped Classical
variable {p t b : ℕ} [Fact p.Prime] {U V M : Type}
    [AddCommGroup U] [Module (Coeff.O p t) U]
    [AddCommGroup V] [Module (Coeff.O p t) V]
    [AddCommGroup M] {D : AddMonoid.End M}
    (q : QACorner.Readings (Coeff.pi p t) V D)
    (f : U →ₗ[Coeff.O p t] V) (inj : Function.Injective f)
    (inside : multiples (Coeff.pi p t) b V ≤ LinearMap.range f)
local notation "π" => Coeff.pi p t
local notation "I" => index q (LinearMap.range f) b

include inj inside in
theorem below_kernel (n : ℕ) (x : U) (hx : (I).proj (q.value (n+b) (f x)) = 0) :
    x ∈ multiples π n U := by
  let z : LinearMap.range f := ⟨f x,⟨x,rfl⟩⟩
  obtain ⟨y,hy⟩ := kernel q (LinearMap.range f) inside n z hx
  obtain ⟨u,hu⟩ := y.prop
  refine ⟨u,inj ?_⟩
  rw [map_smul,hu]
  exact congrArg Subtype.val hy

include inside in
theorem below_onto (n : ℕ) (y : (I).space) (hy : ((I).operator^n) y = 0) :
    ∃ x, (I).proj (q.value (n+b) (f x)) = y := by
  obtain ⟨z,hz⟩ := onto q _ inside n y hy
  obtain ⟨x,hx⟩ := z.prop
  exact ⟨x,by rw [hx]; exact hz⟩

def below : QACorner.Readings π U (I).operator where
  value n := (I).proj.comp ((q.value (n+b)).comp f.toAddMonoidHom)
  zero x := (readings q _ inside).zero ⟨f x,⟨x,rfl⟩⟩
  step n x := by
    change (I).proj (q.value (n+b) (f (π • x))) = _
    rw [map_smul,q.step]
    rfl
  down n x := (readings q _ inside).down n ⟨f x,⟨x,rfl⟩⟩
  kernel := below_kernel q f inj inside
  onto := below_onto q f inside

local notation "r" => below q f inj inside

theorem below_restore (n : ℕ) (x : U) :
    (I).restore ((r).value n x) = q.value n (f x) :=
  q.lower n b (f x)

theorem below_complete (full : q.Complete) : (r).Complete := by
  intro y hz step
  obtain ⟨z,he⟩ := complete q _ inside full y hz step
  obtain ⟨x,hx⟩ := z.prop
  refine ⟨x,fun n => ?_⟩
  change (I).proj (q.value (n+b) (f x)) = _
  rw [hx]
  exact he n

theorem below_separates (sep : q.Separates) : (r).Separates := by
  intro x y he
  apply inj
  apply sep
  intro n
  exact (below_restore q f inj inside n x).symm.trans
    ((congrArg (I).restore (he n)).trans (below_restore q f inj inside n y))

variable {A : Type} (d : QACorner.LocalRule D A)

theorem keep (b : ℕ) {y : A → M} (hy : y ∈ d.test) :
    (D^b) ∘ y ∈ d.test := by
  induction b with
  | zero => rw [pow_zero]; exact hy
  | succ b ih =>
    rw [pow_succ']
    exact d.closed _ ih

theorem preserves (b : ℕ) :
    d.Preserves ((index q (LinearMap.range f) b).restore.comp
      (index q (LinearMap.range f) b).proj) :=
  fun _ _ _ hy => keep d b hy

theorem below_condition {x : A → U} :
    x ∈ (r).condition (d.push (I).proj (I).map_parameter) ↔
    f ∘ x ∈ q.condition d := by
  constructor
  · intro h n
    obtain ⟨_,y,hy,_,eq⟩ := (d.push_mem (I).proj (I).map_parameter).mp (h n)
    have e : q.value n ∘ f ∘ x = (D^b) ∘ y :=
      funext fun a => (below_restore q f inj inside n (x a)).symm.trans
        (congrArg (I).restore (eq a).symm)
    rw [e]
    exact keep d b hy
  intro h n
  exact (d.push_mem (I).proj (I).map_parameter).mpr
    ⟨n+b,_,h (n+b),fun _ => q.killed _ _,fun _ => rfl⟩

end QAInterp.LatticeDigits
#print axioms QAInterp.LatticeDigits.below
#print axioms QAInterp.LatticeDigits.below_restore
#print axioms QAInterp.LatticeDigits.below_complete
#print axioms QAInterp.LatticeDigits.below_separates
#print axioms QAInterp.LatticeDigits.preserves
#print axioms QAInterp.LatticeDigits.below_condition
