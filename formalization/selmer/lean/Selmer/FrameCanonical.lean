import Selmer.FrameGenerator
import Selmer.ArithInvUnique
import Selmer.RootSurjection

/-!
# A uniquely normalized family from local field data

The scalar reduction on H¹ is proved from compatible coordinates on
roots of unity, division, continuity and finite Galois separation.
Normalization refers to the supplied integral class, so changing that
class at higher precision is not silently identified with preserving it.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame
open Matrix Normalize Boundary ContinuousFibre KummerControl
variable {J k : Type} [CommRing J] [StarRing J] [Field k] [StarRing k] [TrivialStar k]
  {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
  {p m : ℕ} [NeZero p] (C : Cyclo.Data J k p) (hm : 0 < m)
  (a : Γ →* Matrix Two Two J) (ν : Γ →* Switches ι p) (d : Γ →* J)

open KummerPreimage
variable [Finite k] {S : Type*} [Fintype S] {A : Sites Γ S} {N : Γ → Filter Γ}
  {O : ∀ v, A.D v → Filter (A.D v)}
  (Q : FixedDiagram A N O (reduce a (C.fJ m)) ν)
  (G : Diagram A (action a C.ρ) N O)
  {E : Type} [AddCommGroup E] [Module C.order E] {geom : Γ →* AddMonoid.End E}
  (D : C.Geometric geom N Two) (e : (Two → J) ≃ₗ[J] D.T)
  (act : ∀ g x, e (a g *ᵥ x) = D.action g (e x))


open Filter Primitive Bar ResidualRows ScalarRealization ScalarRealization.Compact
  Subcomplex ContinuousTail Module ArithDual Duality
variable {r : ℕ} (bound : m ≤ (p-1)*r) (ha : HasDet a d)
  {ω : Γ →* ZMod (p^r)}
  {H : ScalarRealization.Conditions (smallChar C d) N}
  {K : ∀ v, ScalarRealization.Conditions ((smallChar C d).comp (A.loc v)) (O v)}
  {I : ∀ v, (K v).H2 →ₗ[k] k}
  {Λ Z t : Type*} [Group Λ] [Fintype t] [DecidableEq t]
  {q : Λ →* Γ} {M : Λ → Filter Λ} {inertia : Z → Subgroup Λ}
  {l : S → ℕ}
  (Y : ∀ v, ComputedSite C hm a ν d Q G D e act v (l v))
  (b : Basis t k (GlobalSelmer G))
  (sites : AllPlaces.Retained A O q M)
  [FiniteDimensional k (PlaceH1 (action a C.ρ) N)] [FiniteDimensional k (H2 G)]
  [∀ v, FiniteDimensional k (HAt A (action a C.ρ) O v)]
  [∀ v, FiniteDimensional k (LocalH2 G v)]


set_option maxHeartbeats 4500000 in
theorem canonical_family (cover : AllPlaces.Cover q N M inertia)
    (large : 2 < p) (det : ∀ g, coeff C D.prime bound (ω g) = C.fJ m (d g))
    (s : S) (silent : (G.pos s).u0 = ⊥)
    (lc : LC₁ N ω)
    (inj : Function.Injective (LinearMap.pi fun v =>
      ScalarRealization.res (A.loc v) H (K v) (G.loc v)))
    (roots : ∀ w, ArithInv.LocalRoots (reduction C hm D bound) (ω.comp (A.loc w))
      ((smallChar C d).comp (A.loc w)) (O w) p (p^(r-1)))
    (v : S) (z : MixedTrace.cycles (ω.comp (A.loc v)) (O v))
    (one : I v ((K v).cls ⟨_,MixedTrace.reduce_cycle (reduction C hm D bound)
      (char_from_det C hm d D bound det) v z⟩) = 1)
    (glcd : CD k N) (loccd : ∀ v, CD k (O v))
    (recip : ∀ x : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) x) = 0)
    (ex : Exact H K G.loc I) (hi : ∀ v, Function.Injective (I v))
    (dual : ∀ v, Function.Injective (localCup (G.action v) (K v)
      (f := form k) (fun g => small_sim C hm ν (C.prime D.prime D.size) ha (A.loc v g))))
    (pt : Function.Injective (compactCup G (small_sim C hm ν (C.prime D.prime D.size) ha)))
    (glEuler : finrank k (PlaceH1 (action a C.ρ) N) = finrank k (H2 G) + ∑ v, l v)
    (locEuler : ∀ v, finrank k (HAt A (action a C.ρ) O v) =
      2 * (finrank k (LocalH2 G v) + l v))
    (tate : ∀ v, finrank k (LocalH2 G v) ≤ finrank k (LinearMap.ker
      (FibreSubgroup.principal ((action a C.ρ).comp (A.loc v))))) :
    (2 ≤ m → Function.Injective (specialize (ι := ι) (C.reduced_root m))) ∧
    ∃ trace : MixedTrace.Data A ω N O,
      trace.inv v z = 1 ∧
      (∀ T : MixedTrace.Data A ω N O, T.inv v z = 1 → T = trace) ∧
      ArithInv.Matches (K := K) trace (char_from_det C hm d D bound det) I ∧
      Simultaneous (inertia := inertia) C hm ν (C.prime D.prime D.size) D.prime bound trace
        (WeilTower.Family.charts Y) (D.frameAt_compatible e a act) (WeilTower.Family.places Y)
        b sites := by
  classical
  have lift : ∀ v, Function.Surjective (ArithInv.reductionH1
      (ω := ω.comp (A.loc v)) (χ := (smallChar C d).comp (A.loc v))
      (θ := reduction C hm D bound)
      (fun g => char_from_det C hm d D bound det (A.loc v g)) (O v)) :=
    fun w => (roots w).surjective _ (K w).lc
  obtain ⟨distinct,trace,hz,align,result⟩ :=
    from_generator C hm a ν d Q G D e act bound ha Y b sites cover large det s silent lc inj
      lift v z one glcd loccd recip ex hi dual pt glEuler locEuler tate
  refine ⟨distinct,trace,hz,?_,align,result⟩
  have control : ArithInv.Control (A := A) (reduction C hm D bound) ω H K :=
    ⟨char_from_det C hm d D bound det, lc, G.loc, inj, lift⟩
  have nat : ∀ x : k, ∃ j : ℕ, (j : k) = x := by
    have h : Nat.card k ≤ Nat.card (Fin p) := by
      rw [D.size,Nat.card_eq_fintype_card,Fintype.card_fin]
    intro x
    obtain ⟨j,hj⟩ := ((Cyclo.cast_injective D.prime C.char).bijective_of_nat_card_le h).2 x
    exact ⟨j.val,hj⟩
  have step := ArithInv.Step.primePower D.prime (reduction C hm D bound) nat
  have spans := control.spans_at step I recip ex (scalar_CD H glcd) v z one
  intro T ht
  exact spans.data_eq (MixedTrace.zmod (pow_pos (Nat.pos_of_ne_zero D.prime.ne_zero) r))
    T trace (ht.trans hz.symm)

end Selmer.SwitchRing.Frame

#print axioms Selmer.SwitchRing.Frame.canonical_family
