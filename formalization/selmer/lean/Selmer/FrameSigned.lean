import Selmer.FrameCanonical
import Selmer.FrameArithmetic

/-!
# Signed simultaneous presentation in the frame of two geometric columns

The frame is chosen before the local-site comparisons. The signed
specializations and the presentation share the very same action.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic
open Matrix Normalize Boundary ContinuousFibre KummerControl
variable {J k : Type} [CommRing J] [StarRing J] [Field k] [StarRing k] [TrivialStar k]
  {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
  {p m : ℕ} [NeZero p] (C : Cyclo.Data J k p) (hm : 0 < m)

  {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]
  (bR : (Two → R) ≃ₗ[R] T) (L : Γ →* Module.End R T) (dR : Γ →* R) (f : R →+* J)
  (χ : Additive Γ →+ Fin p) (ψ : ι → Additive Γ →+ Fin p)
open KummerPreimage KummerPreimage.Tower
variable [Finite k] {S : Type*} [Fintype S] {A : Sites Γ S} {N : Γ → Filter Γ}
  {O : ∀ v, A.D v → Filter (A.D v)}
  (Q : FixedDiagram A N O (reduce (baseline C χ (baseMatrices L bR f)) (C.fJ m)) (ν ψ))
  (G : Diagram A (action (baseline C χ (baseMatrices L bR f)) C.ρ) N O)
  {E : Type} [AddCommGroup E] [Module C.order E] {geom : Γ →* AddMonoid.End E}
  (D : C.Geometric geom N Two) (u : Two → D.T)
open Filter Primitive Bar ResidualRows ScalarRealization ScalarRealization.Compact
  Subcomplex ContinuousTail Module ArithDual Duality
variable {r : ℕ} (bound : m ≤ (p-1)*r)
  {ω : Γ →* ZMod (p^r)}
  {H : ScalarRealization.Conditions (smallChar C (f.toMonoidHom.comp dR)) N}
  {K : ∀ v, ScalarRealization.Conditions ((smallChar C (f.toMonoidHom.comp dR)).comp (A.loc v)) (O v)}
  {I : ∀ v, (K v).H2 →ₗ[k] k}
  {Λ Z t : Type*} [Group Λ] [Fintype t] [DecidableEq t]
  {q : Λ →* Γ} {M : Λ → Filter Λ} {inertia : Z → Subgroup Λ}
  {l : S → ℕ}
  (b : Basis t k (GlobalSelmer G))
  (sites : AllPlaces.Retained A O q M)
  [FiniteDimensional k (PlaceH1 (action (baseline C χ (baseMatrices L bR f)) C.ρ) N)] [FiniteDimensional k (H2 G)]
  [∀ v, FiniteDimensional k (HAt A (action (baseline C χ (baseMatrices L bR f)) C.ρ) O v)]
  [∀ v, FiniteDimensional k (LocalH2 G v)]


set_option maxHeartbeats 7500000 in
theorem signed_family [IsDomain R] (P : T →ₗ[R] T →ₗ[R] R)
    (alt : ∀ x, P x x = 0) (nz : ∃ x y, P x y ≠ 0)
    (equiv : ∀ g x y, P (L g x) (L g y) = dR g * P x y)
    (fixed : ∀ x, star (f x) = f x)
    (first : ∀ i, (u i).val 1 = (D.first (Pi.single i 1)).val)
    (agree : ColumnsAgree bR L f D u χ)
    (cover : AllPlaces.Cover q N M inertia)
    (large : 2 < p) (det : ∀ g, coeff C D.prime bound (ω g) = C.fJ m ((f.toMonoidHom.comp dR) g))
    (s : S) (silent : (G.pos s).u0 = ⊥)
    (lc : LC₁ N ω)
    (inj : Function.Injective (LinearMap.pi fun v =>
      ScalarRealization.res (A.loc v) H (K v) (G.loc v)))
    (roots : ∀ w, ArithInv.LocalRoots (reduction C hm D bound) (ω.comp (A.loc w))
      ((smallChar C (f.toMonoidHom.comp dR)).comp (A.loc w)) (O w) p (p^(r-1)))
    (v : S) (z : MixedTrace.cycles (ω.comp (A.loc v)) (O v))
    (one : I v ((K v).cls ⟨_,MixedTrace.reduce_cycle (reduction C hm D bound)
      (char_from_det C hm (f.toMonoidHom.comp dR) D bound det) v z⟩) = 1)
    (glcd : CD k N) (loccd : ∀ v, CD k (O v))
    (recip : ∀ x : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) x) = 0)
    (ex : Exact H K G.loc I) (hi : ∀ v, Function.Injective (I v))
    (glEuler : finrank k (PlaceH1 (action (baseline C χ (baseMatrices L bR f)) C.ρ) N) = finrank k (H2 G) + ∑ v, l v)
    (locEuler : ∀ v, finrank k (HAt A (action (baseline C χ (baseMatrices L bR f)) C.ρ) O v) =
      2 * (finrank k (LocalH2 G v) + l v))
    (tate : ∀ v, finrank k (LocalH2 G v) ≤ finrank k (LinearMap.ker
      (FibreSubgroup.principal ((action (baseline C χ (baseMatrices L bR f)) C.ρ).comp (A.loc v))))) :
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
        b sites := by
  obtain ⟨e,mat,ha,col,red,act,sign⟩ := of_columns (ι := ι) bR L f D u χ P alt nz dR
    equiv fixed first agree
  refine ⟨e,ha,act,mat,col,red,sign ψ,?_⟩
  intro Y dual pt
  obtain ⟨distinct,trace,hz,unique,matching,sim⟩ :=
    canonical_family C hm (baseline C χ (baseMatrices L bR f)) (ν ψ) (f.toMonoidHom.comp dR) Q G D e act bound ha Y b sites cover large det s silent
      lc inj roots v z one glcd loccd recip ex hi dual pt glEuler locEuler tate
  refine ⟨distinct,trace,hz,unique,matching,?_,sim⟩
  intro data
  refine data.normalized_ofLocal H K I recip ex v z ?_ ?_
  · rw [hz,map_one,map_one]
  · refine Eq.trans (congrArg (I v) (congrArg (K v).cls ?_)) one
    apply Subtype.ext
    funext g h
    exact reduce_scalar C hm (ι := ι) (coeff C D.prime bound (z.val g h))

end Selmer.SwitchRing.Frame.Arithmetic

#print axioms Selmer.SwitchRing.Frame.Arithmetic.signed_family
