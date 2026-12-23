import MRField.Release.Bridge.ProcyclicDivisor

/-!
# Taking roots inside the extension unramified outside S

The local inertia test must work for every choice of embedding, because
the stabilizer of one root need not be normal. A normal core then gives
a finite Galois extension still in the allowed tower.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4600
namespace ECPoints.Global.Procyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Filter
open scoped Topology
variable {K L : IntermediateField ℚ ℂ}

def rootStabilizer (K : IntermediateField ℚ ℂ) (x : qbar) : Subgroup (GK K) where
  carrier := {g | g.val x = x}
  one_mem' := rfl
  mul_mem' {g h} a b := by
    change g.val (h.val x) = x
    exact (congrArg g.val b).trans a
  inv_mem' {g} a := by
    change g.val.symm x = x
    exact g.val.symm_apply_eq.mpr (Eq.symm a)

theorem rootStabilizer_open (K : IntermediateField ℚ ℂ) (x : qbar) :
    IsOpen (rootStabilizer K x : Set (GK K)) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  exact (continuous_subtype_val.tendsto (1 : GK K)).eventually
    (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x) (1 : GQ))

variable [NumberField K] (S : Set (FinPlace K))

/-- A finite Galois subextension in the tower whose absolute group
lies in the prescribed open subgroup. -/
theorem galois_inside (H : Subgroup (GK K)) (op : IsOpen (H : Set (GK K)))
    (h : ramKernel S ≤ H) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧
      (GKrel K L).Normal ∧ ramKernel S ≤ GKrel K L ∧ GKrel K L ≤ H := by
  have : DiscreteTopology (GK K ⧸ H) := QuotientGroup.discreteTopology op
  have : Finite (GK K ⧸ H) := finite_of_compact_of_discrete
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have op' := H.normalCore.isOpen_of_isClosed_of_finiteIndex
    (H.normalCore_isClosed (H.isClosed_of_isOpen op))
  obtain ⟨L,hL,hKL,e⟩ := exists_GKrel_eq H.normalCore op'
  refine ⟨L,hL,hKL,?_⟩
  rw [e]
  exact ⟨inferInstance,Subgroup.normal_le_normalCore.mpr h,H.normalCore_le⟩

/-- Divisibility of all outside valuations ensures that even the
chosen root is fixed by the full ramification kernel. -/
theorem fixed_root {n : ℕ} (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ n)
    {u : Kˣ} (div : ∀ v ∉ S, (n : ℤ) ∣ valuation v u)
    {x : qbar} (hx : x^n = inclQbar K u) :
    ramKernel S ≤ rootStabilizer K x := by
  apply ramKernel_le S ((rootStabilizer K x).isClosed_of_isOpen (rootStabilizer_open K x))
  intro ℓ hℓ ι hv
  have hn := away (finPlace K ι) hv
  rw [resPrime_finPlace] at hn
  rintro _ ⟨g,hi,rfl⟩
  exact CFT.Kummer.inertia_fix ι hn u (div _ hv) hx ⟨hi,g.property⟩

theorem away_power {p : ℕ} (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)
    (m : ℕ) : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p^m :=
  fun v hv h => away v hv (v.resPrime.property.dvd_of_dvd_pow h)

variable [NumberField L]

omit [NumberField K] in
/-- Recover the radical as a unit in the finite extension. -/
theorem unit_of_fixed_root (hKL : K ≤ L) {x : qbar} (hne : x ≠ 0)
    (fix : GKrel K L ≤ rootStabilizer K x) :
    ∃ a : Lˣ, inclQbar L a.val = x := by
  have h : (x : ℂ) ∈ L :=
    (forall_GK_apply_eq_iff L).mp fun g hg => fix (show
      (⟨g,GK_antitone hKL hg⟩ : GK K) ∈ GKrel K L from hg)
  let b : L := ⟨_,h⟩
  have hb : inclQbar L b = x := rfl
  have ne : b ≠ 0 := by
    intro e
    exact hne (hb.symm.trans (by rw [e,map_zero]))
  exact ⟨Units.mk0 b ne,hb⟩

theorem power_in_extension (hKL : K ≤ L) {n : ℕ} {u : Kˣ} {a : Lˣ}
    (e : (inclQbar L a.val)^n = inclQbar K u.val) :
    a^n = Units.map (inc hKL).toMonoidHom u := by
  apply Units.ext
  apply (inclQbar L).injective
  rw [Units.val_pow_eq_pow_val,map_pow]
  exact e

end ECPoints.Global.Procyclic
#print axioms ECPoints.Global.Procyclic.galois_inside
#print axioms ECPoints.Global.Procyclic.fixed_root
#print axioms ECPoints.Global.Procyclic.power_in_extension
