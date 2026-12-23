import MRField.PadGroups
import OAI.NumberTheory.Transcendence.Arith.Local.Pointed
import OAI.NumberTheory.Transcendence.Arith.Local.Unramified
import OAI.NumberTheory.RankCircuits.EC.Extend

/-!
# Compatibility with an arbitrary marked embedding into the p-adic closure
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace MRField.Ambient
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.RankCircuits
open scoped Classical
open Local
open OAI.NumberTheory.ShaFiniteness
variable {r : Nat.Primes} (e : Pad r) (ι : qbar →+* Qpbar r.val)

def Matches : Prop :=
  ∀ x : qbar, e x.val = algebraMap (Qpbar r.val) (Cp r) (ι x)

theorem exists_match : ∃ e : Pad r, Matches e ι := by
  have : Countable qbar := countable_alg _
  exact EC.extend_pair_Cp qbar.val.toRingHom ((algebraMap _ _).comp ι)

open UniformSpace in
theorem cp_move (g : GQp r.val) :
    ∃ f : Cp r ≃+* Cp r, ∀ x : Qpbar r.val,
      f (algebraMap _ _ x) = algebraMap _ _ (g x) := by
  have iso (τ : GQp r.val) : Isometry τ :=
    AddMonoidHomClass.isometry_of_norm _ fun z => (spectralNorm_eq_of_equiv τ z).symm
  exact ⟨Completion.mapRingEquiv g.toRingEquiv (iso g).continuous (iso g.symm).continuous,
    fun x => Completion.map_coe (iso g).uniformContinuous x⟩

def move (g : GQp r.val) : AutC :=
  (e.trans (cp_move g).choose).trans e.symm

theorem move_eq (g : GQp r.val) (x : ℂ) :
    e (move e g x) = (cp_move g).choose (e x) := e.apply_symm_apply _

theorem move_fixes (g : GQp r.val) : Fixes (move e g) (padQ e) := by
  rintro _ ⟨x,rfl⟩
  apply e.injective
  change e (move e g (padMap e x)) = e (padMap e x)
  rw [move_eq,apply_padMap,IsScalarTower.algebraMap_apply ℚ_[r.val] (Qpbar r.val) (Cp r),
    (cp_move g).choose_spec,g.commutes]

theorem move_inertia (g : GQp r.val) (hg : g ∈ Local.inertia r.val) :
    move e g ∈ OAI.NumberTheory.ShaFiniteness.inertia e := by
  apply fixes_sup.mpr
  refine ⟨move_fixes e g,fixes_adjoin.mpr ?_⟩
  rintro x ⟨m,hm,hx⟩
  apply e.injective
  rw [move_eq]
  have h : (e x)^m = 1 := by rw [← map_pow,hx,map_one]
  have hn : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  obtain ⟨y,hy⟩ := exists_coe_padicAlgCl (p := r) (x := e x)
    (IsAlgebraic.of_pow (Nat.pos_of_ne_zero hn) (by rw [h]; exact isAlgebraic_one))
  have hey : y^m = 1 := (algebraMap (Qpbar r.val) (Cp r)).injective
    (by rw [map_pow,map_one,hy,h])
  have fixed : g y = y := (mem_unram _).mp (root_mem_unram hm hey) g hg
  rw [← hy,(cp_move g).choose_spec,fixed]

theorem moved (h : Matches e ι) (g : GQp r.val) (x : qbar) :
    move e g x.val = (resQ ι g x).val := by
  apply e.injective
  rw [move_eq,h x,h (resQ ι g x),resQ_apply,(cp_move g).choose_spec]

end MRField.Ambient
#print axioms MRField.Ambient.exists_match
#print axioms MRField.Ambient.move_inertia
