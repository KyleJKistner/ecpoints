import MRField.Release.QAInterpCutSupport
import MRField.Release.QACornerOptions

/-! Local membership for the proper vertices in any working lattice.
Only the embedded values are tested on the decomposition group. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7200
namespace QAInterp
open MRField MRField.Orbit SAV Finset MRChecks.Power MRChecks.Interpolation MRChecks.Faces
open scoped Classical
variable {k : Type} [Field k] {A : AbVar k} {p t : ℕ} [hp : Fact p.Prime]
    {P V G : Type} [AddCommGroup P] [Module (Coeff.O p t) P]
    [AddCommGroup V] [Module (Coeff.O p t) V]
    (f : P →ₗ[Coeff.O p t] Trace A p t)
    (τ : G → GK k) (φ : GK k →* Indices p t)
local notation "π" => Coeff.pi p t

def localPoint : Submodule (Coeff.O p t) (G → P) where
  carrier := {x | ∀ n, ∃ y : Points p t (Geom A), ∀ g,
    (f (x g)).val n = scalar p t (φ (τ g))⁻¹ •
      untwisted (pointAction A k) p t (τ g) y - y}
  zero_mem' n := ⟨0,fun _ => by rw [Pi.zero_apply,map_zero,map_zero,smul_zero,sub_zero]; rfl⟩
  add_mem' := by
    intro x z hx hz n
    obtain ⟨u,hu⟩ := hx n
    obtain ⟨v,hv⟩ := hz n
    refine ⟨u+v,fun g => ?_⟩
    rw [Pi.add_apply,map_add]
    change (f (x g)).val n + (f (z g)).val n = _
    rw [hu,hv,map_add,smul_add]
    abel
  smul_mem' := by
    intro r x hx n
    obtain ⟨u,hu⟩ := hx n
    refine ⟨r • u,fun g => ?_⟩
    rw [Pi.smul_apply,map_smul]
    change r • (f (x g)).val n = _
    rw [hu,map_smul,smul_sub,smul_comm r]

theorem localPoint_sat : Sat π (localPoint f τ φ) := by
  intro h x hx n
  have e (y : Trace A p t) (b : ℕ) : (π^b • y).val (n+b) = y.val n := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ' π,mul_smul,← Nat.add_assoc]
      exact ((π^b • y).prop.2 (n+b)).trans ih
  obtain ⟨y,hy⟩ := hx (n+h)
  refine ⟨y,fun g => ?_⟩
  have eq := hy g
  rw [Pi.smul_apply,map_smul] at eq
  exact (e (f (x g)) h).symm.trans eq

theorem localPoint_cross [Group G] (σ : G →* GK k)
    {x : G → P} (hx : x ∈ localPoint f σ φ) (g h : G) :
    f (x (g*h)) = f (x g) + scalar p t (φ (σ g))⁻¹ • actionOn A p t (σ g) (f (x h)) := by
  apply Subtype.ext
  funext n
  obtain ⟨z,hz⟩ := hx n
  let r := twisted (LastStep p t) (pointAction A k) φ
  have e (u : G) : (f (x u)).val n = r (σ u) z - z := by
    rw [hz u,scalar_smul]
    rfl
  change (f (x (g*h))).val n = (f (x g)).val n + scalar p t (φ (σ g))⁻¹ •
    untwisted (pointAction A k) p t (σ g) ((f (x h)).val n)
  rw [scalar_smul]
  change (f (x (g*h))).val n = (f (x g)).val n + r (σ g) ((f (x h)).val n)
  rw [e,e,e,map_mul,map_mul,end_mul,map_sub]
  abel

end QAInterp
#print axioms QAInterp.localPoint_sat
#print axioms QAInterp.localPoint_cross
