import Selmer.MixedExcision
import Selmer.MixedExcisionMarked

/-!
# The specialization formula from a marked switch endpoint

Use the endpoint produced by Origin.endpoint_of_descent. On the enlarged
support only local normalization and the inflated old global classes are
compared. The jet realization and the excision path are constructed here.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.MixedModel.Data
open ContinuousFibre ResidualRows Boundary Subcomplex ScalarRealization
  ScalarRealization.Compact ExcisionTrace Matrix DualNumber TrivSqZeroExt
  ProjectiveTables
open scoped Selmer.Pairing
attribute [local instance] JetRing.finite TraceExtension.dual_finite

variable {E k R V W X Γ S ι : Type*} [CommRing E] [StarRing E] [Finite E]
  [Field k] [StarRing k] [Finite k] [CommRing R] [StarRing R] [Algebra k R]
  [Finite R] [FiniteDimensional k R]
  [AddCommGroup X] [Module E X] [AddCommGroup V] [Module R[ε] V]
  [AddCommGroup W] [Module k W] [Group Γ]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {L : Γ →* Module.End R[ε] V} {L₀ : Γ →* Module.End k W}
  {F : Diagram A L N O} {G : Diagram A L₀ N O}
  {f : Translation.Form R[ε] V} {f₀ : Translation.Form k W}
  {χ : Γ →* R[ε]} {p : V →+ W}
  {Λ T U : Type*} [Group Λ] [Fintype T] [Fintype S] [Fintype ι] [DecidableEq ι]
  {B : Sites Λ U} {e : Retain U T} {r : Arrow B A}
  {N' : Λ → Filter Λ} {O' : ∀ v, B.D v → Filter (B.D v)}
  {L' : Λ →* Module.End R[ε] V} {ξ : Λ →* k}
  {H : Diagram B L' N' O'} {K : Diagram (e.old B) L' N' (e.filters B O')}
  {red : Chart.Transition p f χ f₀ (ξ.comp r.φ) L L₀}
  {charts : Chart.Family p (RingHom.ker red.ρ) f χ f₀ (ξ.comp r.φ) F G}
  {D' : MixedModel.Data red charts}
  {b : Basis ι k (GlobalSelmer G)} {M : Matrix ι ι E}
  {Lsrc : Γ →* Module.End E X} {Fsrc : Diagram A Lsrc N O}
  {fsrc : Translation.Form E X} {χsrc : Γ →* E} {q : X →+ W}
  {ρ : Chart.Transition q fsrc χsrc f₀ (ξ.comp r.φ) Lsrc L₀}
  {source : Chart.Family q (RingHom.ker ρ.ρ) fsrc χsrc f₀ (ξ.comp r.φ) Fsrc G}
  {D : MixedModel.Data ρ source} {φ : E →+* R[ε]} {a : X →+ V}
  (src : D.Realizes b M)
  (change : FibreMorphism.Data Fsrc F φ a)
  (scalar : ∀ s, red.ρ (φ s) = ρ.ρ s) (sq : ∀ x, p (a x) = q x)
  (J : e.Added H K) (P : r.Fits H F)
  (u : ScalarRealization.Data (e.old B) ξ N' (e.filters B O'))
  (v : ScalarRealization.Data A (ξ.comp r.φ) N O)
  (C : ∀ l, Conditions (ξ.comp (B.loc l)) (O' l)) (i : T ↪ S)
  (extra : ∀ w ∉ Set.range i, r.j w ∉ Set.range e.i)
  (matchOld : ∀ z (b : ∀ l, (C l).H2),
    (e.drop B).contribution (e.continuous B N' O') u z (C (e.i z)) (b (e.i z)) =
      r.contribution P.continuous v (i z) (C (r.j (i z))) (b (r.j (i z))))
  (van : Vanishing ξ N') (van' : Vanishing (ξ.comp r.φ) N)
  (split : ∀ a, red.ρ (algebraMap k R[ε] a) = a)
  (norm : D'.Normalized v)
  (normSrc : D.Normalized v)

include src change scalar sq J extra matchOld van van' split norm normSrc in
set_option maxHeartbeats 1500000 in
/-- The mixed matrix specializes to the actual marked target whenever the
entries of the latter are annihilated by the residual maximal ideal. -/
theorem Realizes.switch_endpoint [TrivialStar k] [Module.Free R[ε] V] [Module.Finite R[ε] V]
    {m : Ideal R[ε]} [m.IsMaximal] {x : ι → Λ → V} {Z : Matrix ι ι R}
    (marked : ActionSwitch.Endpoint K f u m x Z)
    (reps : ∀ j, ∃ z : selmerCycles G, z.val = p ∘ (x j ∘ r.φ) ∧ classOfGlobal G z = b j)
    (ann : ∀ a ∈ m, ∀ i j, a.fst * Z i j = 0) :
    M.map φ = Pairing.deform 0 Z := by
  obtain ⟨M',dst⟩ := D'.exists_realization b
  obtain ⟨ext,h,χ',good,kill,sim,char,hx,identified⟩ := marked
  have agree : D.Agree D' := fun w => (norm w).trans (normSrc w).symm
  exact src.switch_identified dst change scalar sq agree J P u v C i extra matchOld
    van van' split norm char good kill sim ext.criterion
    (h := h) (fun j => by rw [hx]; exact reps j) identified ann

end Selmer.MixedModel.Data

#print axioms Selmer.MixedModel.Data.Realizes.switch_endpoint
