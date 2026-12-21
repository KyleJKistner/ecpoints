import Selmer.FrameSigned

/-!
# Simultaneous presentation for a given pair of columns

The type of a presentation is separated from its construction so that
the quantifiers over sites and residual diagrams are elaborated once.
The frame in the conclusion is used in every local test.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic
universe uPlace
open Matrix Normalize Boundary ContinuousFibre KummerControl
variable {J k : Type} [CommRing J] [StarRing J] [Field k] [StarRing k] [TrivialStar k]
  {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
  {p m : ℕ} [NeZero p] (C : Cyclo.Data J k p) (hm : 0 < m)

  {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]
  (bR : (Two → R) ≃ₗ[R] T) (L : Γ →* Module.End R T) (dR : Γ →* R) (f : R →+* J)
  (χ : Additive Γ →+ Fin p) (ψ : ι → Additive Γ →+ Fin p)
open KummerPreimage KummerPreimage.Tower

open Filter Primitive Bar ResidualRows ScalarRealization ScalarRealization.Compact
  Subcomplex ContinuousTail Module ArithDual Duality
variable [Finite k] {N : Γ → Filter Γ}
  {E : Type} [AddCommGroup E] [Module C.order E] {geom : Γ →* AddMonoid.End E}
  (D : C.Geometric geom N Two) (u : Two → D.T)
  {r : ℕ} (bound : m ≤ (p-1)*r)
  (ω : Γ →* ZMod (p^r))
  (det : ∀ g, coeff C D.prime bound (ω g) = C.fJ m ((f.toMonoidHom.comp dR) g))



set_option maxHeartbeats 6000000 in
def Presentations : Prop :=
  ∀ {S : Type*} [Fintype S] {A : Sites Γ S}
  {O : ∀ v, A.D v → Filter (A.D v)}
  (Q : FixedDiagram A N O (reduce (baseline C χ (baseMatrices L bR f)) (C.fJ m)) (ν ψ))
  (G : Diagram A (action (baseline C χ (baseMatrices L bR f)) C.ρ) N O)
  {H : ScalarRealization.Conditions (smallChar C (f.toMonoidHom.comp dR)) N}
  {K : ∀ v, ScalarRealization.Conditions ((smallChar C (f.toMonoidHom.comp dR)).comp (A.loc v)) (O v)}
  {I : ∀ v, (K v).H2 →ₗ[k] k}
  {Λ Z t : Type*} [Group Λ] [Fintype t] [DecidableEq t]
  {q : Λ →* Γ} {M : Λ → Filter Λ} {inertia : Z → Subgroup Λ}
  {l : S → ℕ}
  (b : Basis t k (GlobalSelmer G))
  (sites : AllPlaces.Retained.{_,_,_,uPlace} A O q M)
  [FiniteDimensional k (PlaceH1 (action (baseline C χ (baseMatrices L bR f)) C.ρ) N)] [FiniteDimensional k (H2 G)]
  [∀ v, FiniteDimensional k (HAt A (action (baseline C χ (baseMatrices L bR f)) C.ρ) O v)]
  [∀ v, FiniteDimensional k (LocalH2 G v)]
  (_cover : AllPlaces.Cover q N M inertia) (_large : 2 < p)
    (s : S) (_silent : (G.pos s).u0 = ⊥)
    (_inj : Function.Injective (LinearMap.pi fun v =>
      ScalarRealization.res (A.loc v) H (K v) (G.loc v)))
    (_roots : ∀ w, ArithInv.LocalRoots (reduction C hm D bound) (ω.comp (A.loc w))
      ((smallChar C (f.toMonoidHom.comp dR)).comp (A.loc w)) (O w) p (p^(r-1)))
    (v : S) (z : MixedTrace.cycles (ω.comp (A.loc v)) (O v))
    (_one : I v ((K v).cls ⟨_,MixedTrace.reduce_cycle (reduction C hm D bound)
      (char_from_det C hm (f.toMonoidHom.comp dR) D bound det) v z⟩) = 1)
    (_glcd : CD k N) (_loccd : ∀ v, CD k (O v))
    (recip : ∀ x : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) x) = 0)
    (_ex : Exact H K G.loc I) (_hi : ∀ v, Function.Injective (I v))
    (_glEuler : finrank k (PlaceH1 (action (baseline C χ (baseMatrices L bR f)) C.ρ) N) = finrank k (H2 G) + ∑ v, l v)
    (_locEuler : ∀ v, finrank k (HAt A (action (baseline C χ (baseMatrices L bR f)) C.ρ) O v) =
      2 * (finrank k (LocalH2 G v) + l v))
    (_tate : ∀ v, finrank k (LocalH2 G v) ≤ finrank k (LinearMap.ker
      (FibreSubgroup.principal ((action (baseline C χ (baseMatrices L bR f)) C.ρ).comp (A.loc v))))),
    ∃ (e : (Two → J) ≃ₗ[J] D.T) (ha : HasDet (baseline C χ (baseMatrices L bR f)) (f.toMonoidHom.comp dR))
        (act : ∀ g x, e ((baseline C χ (baseMatrices L bR f)) g *ᵥ x) = D.action g (e x)),
      D.frameMatrix e = (baseline C χ (baseMatrices L bR f)) ∧ (∀ i, e (Pi.single i 1) = u i) ∧
      (∀ x, D.tower.t 1 (e x) = (D.first (C.ρ ∘ x)).val) ∧
      (∀ (t : ι → Fin p) (g : Γ),
      reduce (baseline C (total χ ψ t) (baseMatrices L bR f)) C.ρ g = reduce (baseMatrices L bR f) C.ρ g ∧
      (∀ x : Two → J, specialized (baseline C χ (baseMatrices L bR f)) (ν ψ) (character C.root t) g x =
        negative C (total χ ψ t) g • ((baseMatrices L bR f) g *ᵥ x)) ∧
      ∀ m : ℕ,
      (∀ x : Two → Frame.B C m ι,
        vector (character (C.reduced_root m) t)
          (universal (reduce (baseline C χ (baseMatrices L bR f)) (C.fJ m)) (ν ψ) g x) =
        C.fJ m (negative C (total χ ψ t) g) •
          (reduce (baseMatrices L bR f) (C.fJ m) g *ᵥ vector (character (C.reduced_root m) t) x)) ∧
      (let c := D.frameAt_compatible e (baseline C χ (baseMatrices L bR f)) act
       ∀ (n : ℕ) (x : Two → J),
        (geometricLayers c (atLevel C (baseline C χ (baseMatrices L bR f)) (ν ψ) m)
          (atResidue C (baseline C χ (baseMatrices L bR f)))).twisted (character C.root t) g (pointAt c n x) =
        pointAt c n (negative C (total χ ψ t) g • ((baseMatrices L bR f) g *ᵥ x)))) ∧
      ∀ (Y : ∀ v, ComputedSite C hm (baseline C χ (baseMatrices L bR f)) (ν ψ) (f.toMonoidHom.comp dR) Q G D e act v (l v))
    (_dual : ∀ v, Function.Injective (localCup (G.action v) (K v)
      (f := form k) (fun g => small_sim C hm (ν ψ) (C.prime D.prime D.size) ha (A.loc v g))))
    (_pt : Function.Injective (compactCup G (small_sim C hm (ν ψ) (C.prime D.prime D.size) ha))),
    (2 ≤ m → Function.Injective (specialize (ι := ι) (C.reduced_root m))) ∧
    ∃ trace : MixedTrace.Data A ω N O,
      trace.inv v z = 1 ∧
      (∀ T : MixedTrace.Data A ω N O, T.inv v z = 1 → T = trace) ∧
      ArithInv.Matches (K := K) trace (char_from_det C hm (f.toMonoidHom.comp dR) D bound det) I ∧
      (∀ data : trace.Input (pow_pos (Nat.pos_of_ne_zero D.prime.ne_zero) r)
          (intoGroup C D.prime bound ι)
          (transition C hm (baseline C χ (baseMatrices L bR f)) (ν ψ)
            (f.toMonoidHom.comp dR) (C.prime D.prime D.size)) (WeilTower.Family.charts Y),
        data.model.Normalized (ScalarRealization.Data.ofLocal A H K G.loc I recip)) ∧
      Simultaneous (inertia := inertia) C hm (ν ψ) (C.prime D.prime D.size) D.prime bound trace
        (WeilTower.Family.charts Y) (D.frameAt_compatible e (baseline C χ (baseMatrices L bR f)) act) (WeilTower.Family.places Y)
        b sites

set_option maxHeartbeats 6000000 in
theorem presentations_of_columns [IsDomain R] (P : T →ₗ[R] T →ₗ[R] R)
    (alt : ∀ x, P x x = 0) (nz : ∃ x y, P x y ≠ 0)
    (equiv : ∀ g x y, P (L g x) (L g y) = dR g * P x y)
    (fixed : ∀ x, star (f x) = f x)
    (first : ∀ i, (u i).val 1 = (D.first (Pi.single i 1)).val)
    (agree : ColumnsAgree bR L f D u χ)
    (lc : LC₁ N ω) :
    Presentations C hm bR L dR f χ ψ D u bound ω det := by
  intro S sft A O Q G H K I Λ Z t groupΛ tft teq q M inertia l b sites fg1 fg2 fl1 fl2
    cover large s silent inj roots v z one glcd loccd recip ex hi glEuler locEuler tate
  exact signed_family C hm bR L dR f χ ψ Q G D u bound b sites
    P alt nz equiv fixed first agree cover large det s silent lc inj roots v z one
    glcd loccd recip ex hi glEuler locEuler tate

end Selmer.SwitchRing.Frame.Arithmetic

#print axioms Selmer.SwitchRing.Frame.Arithmetic.presentations_of_columns
