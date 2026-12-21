import Selmer.SwitchTheorem
import Selmer.OldContinuousDescent
import Selmer.RowsPlaces

/-!
# Descent of the old basis for a marked switch
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ActionSwitch.Sources.Origin
open KummerAction LocalQuotient Frobenius Boundary CochainLift OldPrimes
  DualNumber TrivSqZeroExt ContinuousFibre ResidualRows ProjectiveTables Matrix
open scoped Selmer.Pairing

variable {k : Type} {F R Γ Λ S W V ι Δ S₀ : Type*}
  [Field k] [Group Γ] [Group Λ] [Group Δ] [Field F]
  [CommRing R] [StarRing R] [AddCommGroup W] [Module R W]
  {f : Translation.Form R W}
  {N : Λ → Filter Λ} {N₀ : Δ → Filter Δ} {A₀ : Sites Δ S₀}
  {O₀ : ∀ v, A₀.D v → Filter (A₀.D v)} {Lold : Δ →* Module.End R W}
  {C : Diagram A₀ Lold N₀ O₀} {χ : Δ →* R}
  {A : Sites Γ S} {old : Finset S} {c : Cochain f Γ ι} {X : Sources k A N}
  (Y : Origin X c C χ)
  [Algebra k R] [StarRing k] [TrivialStar k] [AddCommGroup V] [Module k V]
  {f₀ : Translation.Form k V} {L₀ : Λ →* Module.End k V} (red : JetReduction c X.π f₀ L₀)
  [Finite R] [Finite W] [Finite k] [FiniteDimensional k R] [Module.Free R W] [Module.Finite R W]
  [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
  {D : Roots k F} {L : Γ →* (F →+* F)}
  {B : KummerAction.Places D L A old} (M : MarkedRoots B)
  (eqχ : c.χ = D.cyclo L (algebraMap k R))
  (units : ∀ a, red.ρ a ≠ 0 → IsUnit a)
  (res : Residue red old) (lost : Y.Lost)
  (matchAt : ∀ v, v ∉ old → v ≠ A.q₀ → v ≠ A.q₁ → M.MatchAt v)

variable {T : ScalarRealization.Data X.full ((D.χ L).comp X.π) N X.O}
  {E : Diagram X.full
    ((Jet.L c (Y.input red M eqχ units res lost matchAt).dir).comp X.π) N X.O}
  (G : Diagram X.full L₀ N X.O)
  (U : Y.LocalLift E old)
  (charts : Chart.Family red.jet (JetRing.m red.ρ.toRingHom)
    (Jet.form f) ((Jet.chi c).comp X.π) f₀ ((D.χ L).comp X.π) E G)
  (inv : (Y.input red M eqχ units res lost matchAt).Invariants X.joint T)


open ResidualSplitting

omit [TrivialStar k] [Finite k] [FiniteDimensional k R] [Module.Free R W] [Module.Finite R W] in
include U charts inv in
set_option maxHeartbeats 1600000 in
theorem admissible (nondeg : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0)
    (a : ι → k) : Y.liftedColumns red a ∈ selmerCycles G := by
  let P := Y.input red M eqχ units res lost matchAt
  let J := Y.presentationData red M eqχ units res lost matchAt G U charts inv
  let low : ∀ v, LowTerms red.jet (E.pos v) (G.pos v) := fun v => (charts v).low
  letI := JetRing.maximal_alg red.ρ
  letI := JetRing.finite R
  let m := JetRing.m red.ρ.toRingHom
  have nil : m ^ (Nat.card R + 1) = ⊥ := JetRing.nilpotent_of_units (ρ := red.ρ.toRingHom) units
  have lin := red.smul_of_pair nondeg
  have closed := E.cycle₁ (s := X.joint) (P.correction (Y.u U)) P.K P.marks.gen J.ho
    P.marks_ok P.fixed_zero J.contains (m := m)
  let b := ResidualRows.columns E G low J.columns
  have hb (a : ι → k) : G.differential₁ (b a) = 0 := by
    choose x hx using fun i => red.aug_surjective (a i)
    have eq : b a = ⟨_,reduce_one E G low (J.columns x)⟩ := by
      apply Subtype.ext
      rw [← show red.aug ∘ x = a from funext hx]
      exact columns_apply E G low J.columns (red.jet_smul lin) x
    rw [eq]
    exact (reduce_cycle E G low nil J.terms (red.jet_iff lin nil) (red.action P.dir) _).mpr (closed _)


  rw [← Y.lifted_eq red, ← Prepared.global_eq red G J low a]
  exact global_mem G _ (hb a)


variable {Lbase : Δ →* Module.End k V} {C₀ : Diagram A₀ Lbase N₀ O₀}
  (base : Chart.Family red.p (RingHom.ker red.ρ.toRingHom) f χ f₀
    (red.ρ.toMonoidHom.comp χ) C C₀)
  (one : Classes (RingHom.ker red.ρ.toRingHom) C.differential₀ C.differential₁ Y.x.linear)
  (desc : OldContinuous.Descent C₀ G Y.π)

omit [TrivialStar k] [Finite k] [FiniteDimensional k R] [Module.Free R W] [Module.Finite R W] in

include U charts inv base one desc in
set_option maxHeartbeats 2200000 in
theorem descended (nondeg : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0) :
    GlobalBasis G (Y.liftedColumns red) := by
  let ρ := red.ρ.toRingHom
  have onto : Function.Surjective ρ := fun a => ⟨algebraMap k R a,red.ρ.commutes a⟩
  letI := RingHom.ker_isMaximal_of_surjective ρ onto
  have smul : ∀ a x, red.p (a • x) = ρ a • red.p x := red.smul_of_pair nondeg
  have ker (x : W) : red.p x = 0 ↔ x ∈ RingHom.ker ρ • (⊤ : Submodule R W) := by
    refine ⟨red.kernel x,fun hx => ?_⟩
    refine Submodule.smul_induction_on (p := fun z => red.p z = 0) hx ?_ ?_
    · intro a ha y _
      rw [smul,RingHom.mem_ker.mp ha,zero_smul]
    · intro a b ha hb
      rw [map_add,ha,hb,add_zero]
  have act (g : Δ) (x : W) : red.p (Lold g x) = Lbase g (red.p x) := by
    obtain ⟨g,rfl⟩ := desc.onto g
    rw [← Y.action,red.act,desc.compatible]
  have agree (i : ι) (g : Λ) : Y.liftedColumns red (Pi.single i 1) g =
      red.p ((Y.x.linear (Pi.single i 1)).val.1 (Y.π g)) := by
    rw [Y.x.linear_single,← Pi.basisFun_apply,liftedColumns,Basis.constr_basis]
    rfl
  exact OldContinuous.basis_descended C C₀ (fun v => (base v).low) Y.x.linear one
    smul (JetRing.ker_nilpotent (ρ := ρ) units) (fun v => (base v).terms)
    ker act red.surj onto rfl (fun v => (base v).compare) G Y.π
    (Y.liftedColumns red) agree (fun v => (base v).positive) desc
    (Y.admissible red M eqχ units res lost matchAt G U charts inv nondeg)


end Selmer.ActionSwitch.Sources.Origin

#print axioms Selmer.ActionSwitch.Sources.Origin.admissible
#print axioms Selmer.ActionSwitch.Sources.Origin.descended
