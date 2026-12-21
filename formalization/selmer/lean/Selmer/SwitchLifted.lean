import Selmer.OldContinuous
import Selmer.SwitchOriginal
import Selmer.MarkedMatching

/-!
# From old continuous cycles to the inputs on the enlarged support
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ActionSwitch.Sources
open KummerAction LocalQuotient Frobenius Boundary CochainLift OldPrimes
  DualNumber TrivSqZeroExt ContinuousFibre ResidualRows ProjectiveTables Matrix
open scoped Selmer.Pairing

variable {k : Type} {F R Γ Λ S W V ι G Δ S₀ : Type*}
  [Field k] [Group Γ] [Group Λ] [Group Δ] [Group G]
  [CommRing R] [StarRing R] [AddCommGroup W] [Module R W]
  {f : Translation.Form R W}
  {N : Λ → Filter Λ} {N₀ : Δ → Filter Δ} {A₀ : Sites Δ S₀}
  {O₀ : ∀ v, A₀.D v → Filter (A₀.D v)} {Lold : Δ →* Module.End R W}
  {C : Diagram A₀ Lold N₀ O₀} {χ : Δ →* R}
  {A : Sites Γ S} {old : Finset S} {c : Cochain f Γ ι} (X : Sources k A N)

structure Origin (X : Sources k A N) (c : Cochain f Γ ι) (C : Diagram A₀ Lold N₀ O₀)
    (χ : Δ →* R) where
  data : OldContinuous.Data C f χ
  x : OldContinuous.Columns C ι
  inj : Primitive.InjectiveH₂ (OldContinuous.places C) χ
  t : R
  half : t + t = 1
  π : Λ →* Δ
  recovered : Primitive.inflate c X.π = Primitive.inflate (data.signed x inj half) π

namespace Origin
variable {X} (Y : Origin X c C χ)

theorem action (g : Λ) : c.L (X.π g) = Lold (Y.π g) :=
  congrArg (fun z : Cochain f Λ ι => z.L g) Y.recovered

theorem global (g : Λ) (i : ι) : c.x (X.π g) i = Y.x.global (Y.π g) i :=
  congrArg (fun z : Cochain f Λ ι => z.x g i) Y.recovered

theorem unramified (g : Λ) (hg : Y.π g = 1) :
    c.L (X.π g) = 1 ∧ c.b (X.π g) = 0 := by
  let b := Y.data.signed Y.x Y.inj Y.half
  have hx (i) : b.x 1 i = 0 := by
    have h := b.x_mul 1 1 i
    rw [one_mul,map_one,Module.End.one_apply] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  refine ⟨by rw [Y.action,hg,map_one],?_⟩
  have he : c.b (X.π g) = b.b (Y.π g) :=
    congrArg (fun z : Cochain f Λ ι => z.b g) Y.recovered
  rw [he,hg]
  ext i j
  have hb := b.b_mul 1 1 i j
  have hz : f.pair 0 (b.L 1 (b.x 1 j)) = 0 := by
    simp
  rw [hx i,hz,sub_zero,one_mul,map_one,one_mul] at hb
  exact add_left_cancel (hb.symm.trans (add_zero _).symm)


def of_record (data : OldContinuous.Data C f χ) (x : OldContinuous.Columns C ι)
    (inj : Primitive.InjectiveH₂ (OldContinuous.places C) χ) {t : R} (half : t+t=1)
    (π : Λ →* Δ) (m : Primitive.Recording (Primitive.inflate (data.signed x inj half) π) G)
    {A : Sites m.Q S} (X : Sources k A N) (he : X.π = m.π) :
    Origin X m.descend C χ where
  data := data
  x := x
  inj := inj
  t := t
  half := half
  π := π
  recovered := by rw [he]; exact m.recover

/-- Inertia at a new site disappears on restriction to the old group. -/
def Lost : Prop :=
  ∀ v, marked A v → ∀ g ∈ (X.source v).inertia, Y.π (X.loc v g) = 1

theorem new_test (lost : Y.Lost) (v : S) (hv : marked A v)
    (a : A.D v) (ha : a ∈ A.inertia v) : c.L (A.loc v a) = 1 ∧ c.b (A.loc v a) = 0 := by
  rw [← (X.source v).image] at ha
  obtain ⟨g,hg,rfl⟩ := ha
  rw [← X.square]
  exact Y.unramified _ (lost v hv g hg)

variable [Algebra k R] [StarRing k] [AddCommGroup V] [Module k V] {f₀ : Translation.Form k V}
  {L₀ : Λ →* Module.End k V} (red : JetReduction c X.π f₀ L₀)

structure Residue (red : JetReduction c X.π f₀ L₀) (old : Finset S) where
  fr : S → V →+ V
  action : ∀ v, relevant A old v → ∀ w, red.p (c.L (A.σ v) w) = fr v (red.p w)
  silent : ∀ v, relevant A old v → ∀ a, fr v a = a → a = 0
  inert : ∀ v : old, ∀ a ∈ A.inertia v, ∀ w, red.p (c.L (A.loc v a) w) = red.p w

def residual [Finite R] (units : ∀ a, red.ρ a ≠ 0 → IsUnit a)
    (res : Residue red old) (lost : Y.Lost) : Residual A old c V :=
  Residual.fromJet A old red units res.fr res.action res.silent res.inert (Y.new_test lost)


section Global
variable [Fintype ι] [DecidableEq ι]

def liftedColumns : (ι → k) →ₗ[k] (Λ → V) :=
  (Pi.basisFun k ι).constr k (fun i g => red.p (Y.x.global (Y.π g) i))

omit [DecidableEq ι] in
theorem lifted_eq :
    globalColumns (s := X.joint) red = Y.liftedColumns red := by
  apply (Pi.basisFun k ι).ext
  intro i
  rw [liftedColumns,globalColumns,Basis.constr_basis,Basis.constr_basis]
  exact funext fun g => congrArg red.p (Y.global g i)

end Global

variable {dir : Direction Γ R} {E : Diagram X.full ((Jet.L c dir).comp X.π) N X.O}

/-- At fixed places the local pullback preserves the old positive submodules
under the constant inclusion. Only degree one is used. -/
structure LocalLift (Y : Origin X c C χ)
    (E : Diagram X.full ((Jet.L c dir).comp X.π) N X.O) (old : Finset S) where
  j : S → S₀
  map : ∀ v, v ∉ old → v ≠ A.q₀ → v ≠ A.q₁ → (X.source v).D →* A₀.D (j v)
  square : ∀ v h h₀ h₁ g, Y.π (X.loc v g) = A₀.loc (j v) (map v h h₀ h₁ g)
  keep : ∀ v h h₀ h₁, ∀ a ∈ (C.pos (j v)).u1,
    (fun g => Jet.incl R (a (map v h h₀ h₁ g))) ∈ (E.pos v).u1


variable (U : Y.LocalLift E old)

def u (v : S) : ι → W := Y.x.primitive (U.j v)

set_option maxHeartbeats 600000 in
omit [Algebra k R] [StarRing k] in
theorem atFixed : E.AtFixed (s := X.joint) (Y.u U) old := by
  intro v h h₀ h₁ i
  have hp := U.keep v h h₀ h₁ _ (Y.x.local_mem (U.j v) i)
  have eq (g : X.full.D v) : Square.pos c (sites A X.source) (Y.u U) i v (X.joint.r v g) =
      Y.x.localImage (U.j v) (U.map v h h₀ h₁ g) i := by
    change c.x (A.loc v ((X.source v).π g)) i -
      (c.L (A.loc v ((X.source v).π g)) (Y.u U v i) - Y.u U v i) = _
    rw [← X.square, Y.global, Y.action, U.square v h h₀ h₁]
    unfold u
    rw [← Y.x.rel,sub_sub_cancel]
  simp only [eq]
  exact hp


end Origin
end Selmer.ActionSwitch.Sources

#print axioms Selmer.ActionSwitch.Sources.Origin.of_record
#print axioms Selmer.ActionSwitch.Sources.Origin.new_test
#print axioms Selmer.ActionSwitch.Sources.Origin.lifted_eq
#print axioms Selmer.ActionSwitch.Sources.Origin.atFixed

