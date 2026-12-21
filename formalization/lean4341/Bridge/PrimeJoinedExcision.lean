import Bridge.PrimeJoined
import Selmer.MixedExcisionTarget

/-!
# A path of comparisons for any computed target

This follows Selmer.MixedExcisionTarget and Selmer.MixedExcision.
We retain the path in the same coefficient ring before testing an
annihilation condition. Thus any target in the socle may be tested
in both directions.
-/

set_option autoImplicit false
open Module (Basis)
noncomputable section
namespace ECPoints.Global.Prime.Excision.Joined
open Selmer
open ContinuousFibre ResidualRows Boundary Subcomplex ScalarRealization
  ScalarRealization.Compact ExcisionTrace Matrix DualNumber TrivSqZeroExt
  ProjectiveTables
open scoped Selmer.Pairing
attribute [local instance] JetRing.finite TraceExtension.dual_finite

private theorem unique_maximal {R k : Type*} [CommRing R] [Field k]
    (ρ : R →+* k) (onto : Function.Surjective ρ) (nil : ∃ n : ℕ, RingHom.ker ρ ^ n = ⊥)
    (m : Ideal R) [hm : m.IsMaximal] : m = RingHom.ker ρ := by
  apply Eq.symm
  apply (RingHom.ker_isMaximal_of_surjective ρ onto).eq_of_le hm.ne_top
  intro x hx
  obtain ⟨n,hn⟩ := nil
  have e := Ideal.pow_mem_pow hx n
  rw [hn,Ideal.mem_bot] at e
  exact hm.isPrime.mem_of_pow_mem n (e.symm ▸ m.zero_mem)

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
set_option maxHeartbeats 2400000 in
theorem marked [TrivialStar k] [Module.Free R[ε] V] [Module.Finite R[ε] V]
    {m : Ideal R[ε]} [m.IsMaximal] {x : ι → Λ → V} {Z : Matrix ι ι R}
    (marked : ActionSwitch.Endpoint K f u m x Z)
    (reps : ∀ j, ∃ z : selmerCycles G, z.val = p ∘ (x j ∘ r.φ) ∧ classOfGlobal G z = b j)
    : Transfer.Joined m (M.map φ) (Pairing.deform 0 Z) := by
  obtain ⟨M',dst⟩ := D'.exists_realization b
  obtain ⟨ext,h,χ',good,kill,sim,char,hx,identified⟩ := marked
  have agree : D.Agree D' := fun w => (norm w).trans (normSrc w).symm
  have me := unique_maximal red.ρ red.surj D'.nil m
  subst m
  have edge := src.step_of_cups dst change scalar sq (D.cup_agreement D' change van' agree sq)
  obtain ⟨M₁,Q,model,hU,_,equiv,_⟩ := identified
  have path := dst.joined_added J P u v (char ▸ sim) (char ▸ good) van van'
    (J.equal_sum P u v C i extra matchOld) split norm (K.admissible f χ' good)
    kill sim (u.dual_eq R) ext.criterion (JetRing.half_spec R D'.odd)
    (h := h) (fun j => by rw [hx]; exact reps j) model
  obtain ⟨n,hn⟩ := D'.nil
  let := RingHom.ker_isMaximal_of_surjective red.ρ red.surj
  exact .trans _ _ _ (.trans _ _ _ (.rel _ _ edge) (.symm _ _ path)) (coordinates hn hU equiv)

end ECPoints.Global.Prime.Excision.Joined
#print axioms ECPoints.Global.Prime.Excision.Joined.marked
