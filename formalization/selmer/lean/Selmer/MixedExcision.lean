import Selmer.MixedExcisionSpan
import Selmer.SwitchDescent

/-!
# The marked derivative of a mixed-characteristic realization

Omit silent places and then inflate at the jet endpoint. The marked
switch supplies a presentation on the small support. Both comparison
edges are constructed here, and the socle hypothesis removes both
changes of coordinates.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.MixedModel.Data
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
  {b : Basis ι k (GlobalSelmer G)} {M' : Matrix ι ι R[ε]} {M : Matrix ι ι E}
  {Lsrc : Γ →* Module.End E X} {Fsrc : Diagram A Lsrc N O}
  {fsrc : Translation.Form E X} {χsrc : Γ →* E} {q : X →+ W}
  {ρ : Chart.Transition q fsrc χsrc f₀ (ξ.comp r.φ) Lsrc L₀}
  {source : Chart.Family q (RingHom.ker ρ.ρ) fsrc χsrc f₀ (ξ.comp r.φ) Fsrc G}
  {D : MixedModel.Data ρ source} {φ : E →+* R[ε]} {a : X →+ V}
  (src : D.Realizes b M) (dst : D'.Realizes b M')
  (change : FibreMorphism.Data Fsrc F φ a)
  (scalar : ∀ s, red.ρ (φ s) = ρ.ρ s) (sq : ∀ x, p (a x) = q x)
  (agree : D.Agree D')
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

variable {Y : ℕ → Type*} [∀ n, AddCommGroup (Y n)] [∀ n, Module R[ε] (Y n)]
  {g : K.Y →ₗ[R[ε]] Y 0} {d : ∀ n, Y n →ₗ[R[ε]] Y (n+1)}
  {h : (ι → R[ε]) →ₗ[R[ε]] K.X} {χ' : Λ →* R[ε]}
  (char : χ' = twist R[ε] ξ)
  (good : ∀ z, (K.pos z).Good f (χ'.comp ((e.old B).loc z)))
  (kill : Descends (e.old B) χ' (u.dual R) N' (e.filters B O'))
  (sim : ∀ g x y, f.pair (L' g x) (L' g y) = χ' g * f.pair x y)
  (criterion : ∀ y, g y = 0 ↔ upper (e.old B) L' y.val = 0)
  (reps : ∀ j, ∃ z : selmerCycles G, z.val = p ∘ ((h (Pi.single j 1)).val.1 ∘ r.φ) ∧
    classOfGlobal G z = b j)

include src dst change scalar sq agree J extra matchOld van van' split norm char criterion reps in
set_option maxHeartbeats 2000000 in
/-- Apply the output of the marked switch on the smaller support. The
basis condition concerns the global part of the prescribed columns only.
No equality or path of matrices is assumed. -/
theorem Realizes.switch_identified {m : Ideal R[ε]} [m.IsMaximal] {Z : Matrix ι ι R}
    (identified : ActionSwitch.Identified m (JetRing.half k R)
      K.differential₀ K.differential₁ g d h
      ((K.admissible f χ' good).evaluated kill sim K.stable).cups Z)
    (ann : ∀ x ∈ m, ∀ i j, x.fst * Z i j = 0) :
    M.map φ = Pairing.deform 0 Z := by
  have me := unique_maximal red.ρ red.surj D'.nil m
  subst m
  have edge := src.step_of_cups dst change scalar sq (D.cup_agreement D' change van' agree sq)
  obtain ⟨M₁,Q,model,_,_,_,literal⟩ := identified
  have path := dst.joined_added J P u v (char ▸ sim) (char ▸ good) van van'
    (J.equal_sum P u v C i extra matchOld) split norm (K.admissible f χ' good)
    kill sim (u.dual_eq R) criterion (JetRing.half_spec R D'.odd) reps model
  exact (literal ann).2 _ (.trans _ _ _ path (.symm _ _ (.rel _ _ edge)))

end Selmer.MixedModel.Data

#print axioms Selmer.MixedModel.Data.Realizes.switch_identified
