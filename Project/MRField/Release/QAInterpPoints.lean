import MRField.Release.QAInterpTate

/-! Actual PointTower representatives. At fixed support a common character
on each decomposition subgroup suffices. Elsewhere use a good inertia
element in the character kernel. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace QAInterp
open MRField MRField.Orbit SAV MRChecks.Power
open scoped Classical
variable {k : Type} [Field k] (A : AbVar k) {p t : ℕ} [hp : Fact p.Prime]
    {φ : GK k →* Indices p t} {hc : IsLocallyConstant φ}
    (P : PointTower A p t φ hc)

def kummer (g : GK k) : Trace A p t :=
  ⟨fun n => P.z n g,by
    have h := (ramified p t (pointAction A k) φ hc).stable
    refine ⟨?_,fun n => (pi_smul _).trans (P.compatible h n g)⟩
    simpa using P.torsion h 0 g⟩

theorem kummer_cross (g h : GK k) :
    kummer A P (g*h) = kummer A P g +
      scalar p t (φ g)⁻¹ • rep (pointAction A k) p t g (kummer A P h) := by
  apply Subtype.ext
  funext n
  change P.z n (g*h) = P.z n g + scalar p t (φ g)⁻¹ •
    untwisted (pointAction A k) p t g (P.z n h)
  rw [scalar_smul]
  exact (P.crossed n).2 g h

theorem kummer_nonzero (full : P.Full) :
    kummer A P ∉ multiples (Coeff.pi p t) 1 (GK k → Trace A p t) := by
  intro h
  apply full 1 0 one_pos 0 (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1,one_pos,one_smul _ _⟩)
  funext g
  have hz := (value_zero (kummer A P g) 1).mpr ((pi_mem _).mp h g)
  rw [pow_zero,AddMonoid.End.one_apply,DiscreteAction.boundary,map_zero,sub_zero]
  exact hz

def Quiet (p : ℕ) (g : GK k) :=
  ∀ (x : Geom A) (n : ℕ), (p^n) • ((pointAction A k).act g x - x) = 0 →
    (pointAction A k).act g x = x

theorem inertia (g : GK k) (good : Quiet A p g) (triv : φ g = 1) :
    kummer A P g = 0 := by
  apply Subtype.ext
  funext n
  have r := ramified p t (pointAction A k) φ hc
  have kill := r.killed (P.torsion r.stable n g)
  change P.z n g = 0
  apply Subtype.ext
  funext i
  have e := congrFun (congrArg Subtype.val kill) i
  change (p^n) • ((pointAction A k).act g ((P.y n).val ((φ g)⁻¹ * i)) - (P.y n).val i) = 0 at e
  change (pointAction A k).act g ((P.y n).val ((φ g)⁻¹ * i)) - (P.y n).val i = 0
  rw [triv,inv_one,one_mul] at e ⊢
  exact sub_eq_zero.mpr (good _ n e)


variable {V : Type} (places : V → Set (GK k)) (ψ : V → GK k → Indices p t)

/-- Finite-level local boundaries for a prescribed common action.
The local subsets can be the chosen decomposition subgroups. -/
def conditions : Submodule (Coeff.O p t) (GK k → Trace A p t) where
  carrier := {x | ∀ n, IsLocallyConstant (fun g => (x g).val n) ∧
    ∀ v, ∃ y : Points p t (Geom A), ∀ g ∈ places v,
      (x g).val n = scalar p t (ψ v g)⁻¹ • untwisted (pointAction A k) p t g y - y}
  zero_mem' := fun _ =>
    ⟨IsLocallyConstant.const _,fun _ => ⟨0,fun _ _ => by rw [map_zero,smul_zero,sub_zero]; rfl⟩⟩
  add_mem' := by
    intro x y hx hy n
    refine ⟨(hx n).1.add (hy n).1,fun v => ?_⟩
    obtain ⟨a,ha⟩ := (hx n).2 v
    obtain ⟨b,hb⟩ := (hy n).2 v
    refine ⟨a+b,fun g hg => ?_⟩
    change (x g).val n + (y g).val n = _
    rw [ha g hg,hb g hg,map_add,smul_add]
    abel
  smul_mem' := by
    intro c x hx n
    refine ⟨(hx n).1.comp (c • ·),fun v => ?_⟩
    obtain ⟨a,ha⟩ := (hx n).2 v
    refine ⟨c • a,fun g hg => ?_⟩
    change c • (x g).val n = _
    rw [ha g hg,map_smul,smul_sub,smul_comm c]

theorem common_local (agree : ∀ v, ∀ g ∈ places v, φ g = ψ v g) :
    kummer A P ∈ conditions A places ψ := by
  intro n
  refine ⟨(P.crossed n).1,fun v => ⟨P.y n,fun g hg => ?_⟩⟩
  rw [← agree v g hg,scalar_smul]
  rfl

/-- Continuity at each level survives the rational saturation used by
Integrality. This is needed when bounding the fixed residual group. -/
theorem sat_continuous {x : GK k → Trace A p t}
    (hx : x ∈ sat (Coeff.pi p t) (conditions A places ψ)) (n : ℕ) :
    IsLocallyConstant (fun g => (x g).val n) := by
  obtain ⟨m,h⟩ := hx
  have e (y : Trace A p t) (b : ℕ) : (Coeff.pi p t ^ b • y).val (n+b) = y.val n := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ' (Coeff.pi p t),mul_smul,← Nat.add_assoc]
      exact ((Coeff.pi p t ^ b • y).prop.2 (n+b)).trans ih
  have h' : IsLocallyConstant (fun g => (Coeff.pi p t ^ m • x g).val (n+m)) :=
    (h (n+m)).1
  simpa only [e] using h'

end QAInterp
#print axioms QAInterp.kummer_cross
#print axioms QAInterp.kummer_nonzero
#print axioms QAInterp.inertia
#print axioms QAInterp.common_local
#print axioms QAInterp.sat_continuous
