import ReducedTables
import Selmer.FrameNormSigned

/-!
# An exact alternative to Frame.Arithmetic.Presentations

The statement here copies the original interface from FramePresentations.lean
up to the last two arguments, which are replaced by three finite tables.
The proof works in both directions, using exactly the same constructed frame.
-/
set_option autoImplicit false
open Module (Basis)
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
def FinitePresentations : Prop :=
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
    (_tests : ArithDual.Audit.Reduced G (small_sim C hm (ν ψ) (C.prime D.prime D.size) ha) H K I recip),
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


universe uS uL uZ ut
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
theorem presentations_iff :
    Presentations.{uPlace,_,_,_,_,uS,uL,uZ,ut} C hm bR L dR f χ ψ D u bound ω det ↔
    FinitePresentations.{uPlace,_,_,_,_,uS,uL,uZ,ut} C hm bR L dR f χ ψ D u bound ω det := by
  constructor
  · intro h S sft A O Q G H K I Λ Z t groupΛ tft teq q M inertia l b sites fg1 fg2 fl1 fl2
      cover large s silent inj roots v z one glcd loccd recip ex hi glEuler locEuler tate
    obtain ⟨e,ha,act,h₁,h₂,h₃,h₄,h₅⟩ :=
      @h S sft A O Q G H K I Λ Z t groupΛ tft teq q M inertia l b sites fg1 fg2 fl1 fl2 cover large s silent inj roots v z one glcd loccd recip ex hi
        glEuler locEuler tate
    have iffTests := ArithDual.Audit.tables_iff G
      (small_sim C hm (ν ψ) (C.prime D.prime D.size) ha) H K I recip glcd ex hi l glEuler locEuler
    refine ⟨e,ha,act,h₁,h₂,h₃,h₄,?_⟩
    intro Y tests
    have d (w : S) : finrank k (HAt A (action (baseline C χ (baseMatrices L bR f)) C.ρ) O w)
        ≤ 2*finrank k (positiveAt G w) :=
      (locEuler w).le.trans (Nat.mul_le_mul_left 2
        ((Nat.add_le_add_right (tate w) (l w)).trans (Y w).rank))
    have reduced := ArithDual.Audit.reduce_iff G
      (small_sim C hm (ν ψ) (C.prime D.prime D.size) ha) H K I recip hi
      (fun w => (Y w).chart.good₀) d
    obtain ⟨dual,pt⟩ := iffTests.mp (reduced.mp tests)
    exact h₅ Y dual pt
  · intro h S sft A O Q G H K I Λ Z t groupΛ tft teq q M inertia l b sites fg1 fg2 fl1 fl2
      cover large s silent inj roots v z one glcd loccd recip ex hi glEuler locEuler tate
    obtain ⟨e,ha,act,h₁,h₂,h₃,h₄,h₅⟩ :=
      @h S sft A O Q G H K I Λ Z t groupΛ tft teq q M inertia l b sites fg1 fg2 fl1 fl2 cover large s silent inj roots v z one glcd loccd recip ex hi
        glEuler locEuler tate
    have iffTests := ArithDual.Audit.tables_iff G
      (small_sim C hm (ν ψ) (C.prime D.prime D.size) ha) H K I recip glcd ex hi l glEuler locEuler
    refine ⟨e,ha,act,h₁,h₂,h₃,h₄,?_⟩
    intro Y dual pt
    have d (w : S) : finrank k (HAt A (action (baseline C χ (baseMatrices L bR f)) C.ρ) O w)
        ≤ 2*finrank k (positiveAt G w) :=
      (locEuler w).le.trans (Nat.mul_le_mul_left 2
        ((Nat.add_le_add_right (tate w) (l w)).trans (Y w).rank))
    have reduced := ArithDual.Audit.reduce_iff G
      (small_sim C hm (ν ψ) (C.prime D.prime D.size) ha) H K I recip hi
      (fun w => (Y w).chart.good₀) d
    exact h₅ Y (reduced.mpr (iffTests.mpr ⟨dual,pt⟩))

end Selmer.SwitchRing.Frame.Arithmetic
#print axioms Selmer.SwitchRing.Frame.Arithmetic.presentations_iff
