import MRField.PadWitness
import MRField.RamifiedCondition

/-!
# The local records of actual Selmer cocycles

Unramified projection forces zero inertia. At a ramified projection
a single global geometric torsion point realizes the whole local
coboundary. No global vanishing of the cohomology class is required.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 860000
namespace MRField.Ambient
open SAV SAV.Descent OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits
open scoped Classical
variable {k K : Type} [Field k] [NumberField k] [Algebra k ℂ]
  [Field K] [NumberField K] [Algebra k K]
  {i : AlgebraicClosure K →ₐ[k] ℂ} {r : Nat.Primes} {e : Pad r}
  {A : AbVar k} (B : Alignment i e) {p a l : ℕ} [hp : Fact p.Prime]
  {φ : GK K →* Orbit.Indices p a} {hc : IsLocallyConstant φ}
open Change Orbit Isogeny
variable (N : Kernel (Change.model A φ hc) (D A p a K) l)
  {n : ℕ} {z : GK K → N.Space} (hz : z ∈ N.admissible)
  (tors : ∀ g, (p^n) • z g = 0)
  (ok : (action A i).InertiaGood r) (away : ¬ r.val ∣ p)

theorem branch :
    atInertia i e ≤ φ.ker ↔
      inertiaGroup (ground i) e ≤ (φ.comp (restriction i e)).ker := by
  refine ⟨fun h g hg => h ⟨g,hg,rfl⟩,?_⟩
  rintro h _ ⟨g,hg,rfl⟩
  exact h hg

include hz tors ok away

theorem quiet (hu : atInertia i e ≤ φ.ker) :
    ∀ g ∈ atInertia i e, z g = 0 := by
  let T := (alignment i e).some
  obtain ⟨w,hw,he⟩ := killed_witness T N hz tors
  rintro _ ⟨g,hg,rfl⟩
  have hf : (T.twistedAt A φ).act g w = w :=
    inertia_trivial (T.local_good A ok away) hw hg ((branch.mp hu) hg)
  apply N.send_injective T.lift
  rw [← he,DiscreteAction.boundary,hf,sub_self,map_zero,map_zero]

theorem loud (hr : ¬ atInertia i e ≤ φ.ker) :
    ∃ x : N.Space, (p^(l+n+1)) • x = 0 ∧
      ∀ g ∈ atPlace i e, N.action.boundary x g = z g := by
  let T := (alignment i e).some
  obtain ⟨w,hw,he⟩ := killed_witness T N hz tors
  obtain ⟨y,hy,hb⟩ := inertia_primitive (T.local_good A ok away)
    (PowAPI.surj A (AlgebraicClosure T.v.Completion) hp.out.pos) (mt branch.mpr hr) w hw
  obtain ⟨x,hx,rfl⟩ := torsion_descend A T.lift (pow_pos hp.out.pos _) y hy
  refine ⟨N.q x,by rw [← map_nsmul,hx,map_zero],?_⟩
  rintro _ ⟨g,rfl⟩
  apply N.send_injective T.lift
  rw [← unlift T N x g,hb,he]

theorem local_condition (hr : ¬ atInertia i e ≤ φ.ker) (H : N.Subspace)
    (hH : ∀ g, z g ∈ H.H) :
    (fun g : atPlace i e => z g.val) ∈ N.condition H (atPlace i e) (Coeff.e p a) := by
  obtain ⟨x,hx,he⟩ := loud N hz tors ok away hr
  exact (N.condition_iff H (global_good i e A ok away) hr (inertia_le i e) _).mpr
    ⟨fun _ => hH _,_,x,hx,funext fun t => he t.val t.prop⟩

end MRField.Ambient
#print axioms MRField.Ambient.quiet
#print axioms MRField.Ambient.local_condition
