import PowerNorm
import ReducedTables

/-!
# Finite certificates in the prime-power version

The same choice of primitive order, signed point frame, site family
and precision as in PowerNorm. Only the duality verification changes.
-/
set_option autoImplicit false
open Module (Basis)
noncomputable section
namespace ECPoints.PrimePowerSwitch
universe uPlace uS uΛ uZ ut
open Selmer Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Matrix Normalize Boundary ContinuousFibre KummerControl KummerPreimage KummerPreimage.Tower
open Filter Primitive Bar ResidualRows ScalarRealization ScalarRealization.Compact
  Subcomplex ContinuousTail Module ArithDual Duality Additive

section Frame

variable {J k : Type} [CommRing J] [StarRing J] [Field k] [StarRing k] [TrivialStar k]
  [Finite k] [IsDomain J] {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
  {p exp nS m r : ℕ} [NeZero nS] (C : Cyclo.Data J k nS) (hm : 0 < m)
  (a : Γ →* Matrix Two Two J) (ν : Γ →* Switches ι nS) (d : Γ →* J)
  {N : Γ → Filter Γ} {E : Type} [AddCommGroup E] {geom : Γ →* AddMonoid.End E}
  {W : KummerPreimage.Tower C.π (integral a) N geom} (c : W.Compatible)
  (hp : Irreducible p) (hS : nS = p^(exp+1))
  (primitive : IsPrimitiveRoot C.u nS) (size : Nat.card k = p)
  (bound : m ≤ nS.totient*r) (ha : HasDet a d) (ω : Γ →* ZMod (p^r))
  (det : ∀ g, traceScalar C hp hS primitive bound (ω g) = C.fJ m (d g))

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 8000000 in
def CheckedFrame : Prop :=
  ∀ {S : Type*} [Fintype S] {A : Sites Γ S}
  {O : ∀ v, A.D v → Filter (A.D v)}
  (Q : FixedDiagram A N O (reduce a (C.fJ m)) ν)
  (G : Diagram A (action a C.ρ) N O)
  {H : ScalarRealization.Conditions (smallChar C d) N}
  {K : ∀ v, ScalarRealization.Conditions ((smallChar C d).comp (A.loc v)) (O v)}
  {I : ∀ v, (K v).H2 →ₗ[k] k}
  {Λ Z t : Type*} [Group Λ] [Fintype t] [DecidableEq t]
  {q : Λ →* Γ} {M : Λ → Filter Λ} {inertia : Z → Subgroup Λ}
  {l : S → ℕ}
  (b : Basis t k (GlobalSelmer G))
  (sites : AllPlaces.Retained.{_,_,_,uPlace} A O q M)
  [FiniteDimensional k (PlaceH1 (action a C.ρ) N)] [FiniteDimensional k (H2 G)]
  [∀ v, FiniteDimensional k (HAt A (action a C.ρ) O v)]
  [∀ v, FiniteDimensional k (LocalH2 G v)]
  (_cover : AllPlaces.Cover q N M inertia) (_large : 2 < p)
    (s : S) (_silent : (G.pos s).u0 = ⊥)
    (_inj : Function.Injective (LinearMap.pi fun v =>
      ScalarRealization.res (A.loc v) H (K v) (G.loc v)))
    (_roots : ∀ w, ArithInv.LocalRoots (traceReduction C hm hp hS primitive bound) (ω.comp (A.loc w))
      ((smallChar C d).comp (A.loc w)) (O w) p (p^(r-1)))
    (v : S) (z : MixedTrace.cycles (ω.comp (A.loc v)) (O v))
    (_one : I v ((K v).cls ⟨_,MixedTrace.reduce_cycle (traceReduction C hm hp hS primitive bound)
      (small_from_det C hm d hp hS primitive bound det) v z⟩) = 1)
    (_glcd : CD k N) (_loccd : ∀ v, CD k (O v))
    (recip : ∀ x : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) x) = 0)
    (_ex : Exact H K G.loc I) (_hi : ∀ v, Function.Injective (I v))
    (_glEuler : finrank k (PlaceH1 (action a C.ρ) N) = finrank k (H2 G) + ∑ v, l v)
    (_locEuler : ∀ v, finrank k (HAt A (action a C.ρ) O v) =
      2 * (finrank k (LocalH2 G v) + l v))
    (_tate : ∀ v, finrank k (LocalH2 G v) ≤ finrank k (LinearMap.ker
      (FibreSubgroup.principal ((action a C.ρ).comp (A.loc v))))),
    ∀ (Y : WeilTower.Family c (atLevel C a ν m) (atResidue C a) Q G
      (transition C hm a ν d (digits_surjective C hp hS size))
      (C.digits (digits_surjective C hp hS size)) hm l)
    (_tables : ArithDual.Audit.Reduced G (small_sim C hm ν (digits_surjective C hp hS size) ha)
      H K I recip),
    (p^exp < m → Function.Injective (specialize (ι := ι) (C.reduced_root m))) ∧
    ∃ trace : MixedTrace.Data A ω N O,
      trace.inv v z = 1 ∧
      (∀ T : MixedTrace.Data A ω N O, T.inv v z = 1 → T = trace) ∧
      ArithInv.Matches (K := K) trace (small_from_det C hm d hp hS primitive bound det) I ∧
      (∀ data : trace.Input (pow_pos (Nat.pos_of_ne_zero hp.ne_zero) r)
          (traceMap C hp hS primitive bound ι)
          (transition C hm a ν
            d (digits_surjective C hp hS size)) (WeilTower.Family.charts Y),
        data.model.Normalized (ScalarRealization.Data.ofLocal A H K G.loc I recip)) ∧
      SimultaneousPower (inertia := inertia) C hm ν (digits_surjective C hp hS size) hp hS primitive bound trace
        (WeilTower.Family.charts Y) c (WeilTower.Family.places Y)
        b sites

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 9000000 in
theorem for_frame_finite (lc : LC₁ N ω) :
    CheckedFrame.{uPlace,_,_,uS,uΛ,uZ,ut} C hm a ν d c hp hS primitive size bound ha ω det := by
  intro S sft A O Q G H K I Λ Z t groupΛ tft teq q M inertia l b sites fg1 fg2 fl1 fl2
    cover large s silent inj roots v z one glcd loccd recip ex hi glEuler locEuler tate
    Y tests
  have dim (w : S) : finrank k (HAt A (action a C.ρ) O w) ≤ 2*finrank k (positiveAt G w) :=
    (locEuler w).le.trans (Nat.mul_le_mul_left 2
      ((Nat.add_le_add_right (tate w) (l w)).trans (Y w).rank))
  have x := (ArithDual.Audit.reduce_iff G (small_sim C hm ν (digits_surjective C hp hS size) ha)
    H K I recip hi (fun w => (Y w).chart.good₀) dim).mp tests
  obtain ⟨dual,pt⟩ := (ArithDual.Audit.tables_iff G
    (small_sim C hm ν (digits_surjective C hp hS size) ha)
    H K I recip glcd ex hi l glEuler locEuler).mp x
  have h : ForFrame.{uPlace,_,_,uS,uΛ,uZ,ut} C hm a ν d c hp hS primitive size bound ha ω det := for_frame C hm a ν d c hp hS primitive size bound ha ω det lc
  exact @h S sft A O Q G H K I Λ Z t groupΛ tft teq q M inertia l b sites fg1 fg2 fl1 fl2
    cover large s silent inj roots v z one glcd loccd recip ex hi glEuler locEuler tate Y dual pt

end Frame

section Norm

variable {J k E : Type} [CommRing J] [StarRing J] [Field k] [Finite k]
  [StarRing k] [TrivialStar k] [IsDomain J] [AddCommGroup E]
  {Γ ι R : Type*} [Group Γ] [CommRing R] [Fintype ι] [DecidableEq ι]
  {p exp nS m r : ℕ} [NeZero nS] (C : Cyclo.Data J k nS) (hm : 0 < m)
  {ρ : R →+* k} {H : Γ →* AddMonoid.End E} {F : Γ → Filter Γ} (D₀ : TateData p ρ H F)
  (hS : nS = p^(exp+1)) (primitive : IsPrimitiveRoot C.u nS) (complete : Complete C.π)
  (d : Γ →* R) (χ : Additive Γ →+ Fin nS) (ψ : ι → Additive Γ →+ Fin nS)
  (lc : LC₁ F (fun g => χ (ofMul g))) (bound : m ≤ nS.totient*r)

section FixedOrder
variable [Module C.order (Core p (p^exp) nS E)]
  (rot : ∀ x : Core p (p^exp) nS E, C.rootInOrder • x = spin p (p^exp) nS E x)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 6500000 in
def CheckedPresentation : Prop :=
  let D := pointData (plain C D₀ hS primitive complete rot) χ lc
  let f := coefficient D₀ C complete
  let B₀ := baseMatrices D₀.action D₀.basis f
  let B := baseline C χ B₀
  ∃ (e : (Two → J) ≃ₗ[J] D.T)
    (ha : HasDet B (f.toMonoidHom.comp d))
    (act : ∀ g x, e (B g *ᵥ x) = D.action g (e x)),
    D.frameMatrix e = B ∧
    (∀ x, e (f ∘ x) = ordinaryMap C D₀ hS primitive complete rot f (D₀.basis x)) ∧
    (∀ x, D.tower.t 1 (e x) = (D.first (C.ρ ∘ x)).val) ∧
    (let c := D.frameAt_compatible e B act
     ∀ (t : ι → Fin nS) (g : Γ),
       reduce (baseline C (total χ ψ t) B₀) C.ρ g = reduce B₀ C.ρ g ∧
       (∀ x : Two → J, specialized B (ν ψ) (character C.root t) g x =
          negative C (total χ ψ t) g • (B₀ g *ᵥ x)) ∧
       ∀ j : ℕ,
         (∀ x : Two → Frame.B C j ι,
           vector (character (C.reduced_root j) t)
             (universal (reduce B (C.fJ j)) (ν ψ) g x) =
           C.fJ j (negative C (total χ ψ t) g) •
             (reduce B₀ (C.fJ j) g *ᵥ vector (character (C.reduced_root j) t) x)) ∧
         (∀ n (x : Two → J),
           (geometricLayers c (atLevel C B (ν ψ) j)
             (atResidue C B)).twisted (character C.root t) g (pointAt c n x) =
             pointAt c n (negative C (total χ ψ t) g • (B₀ g *ᵥ x))) ∧
         ∀ x : primaryGroup c,
           let y := ((geometricLayers c (atLevel C B (ν ψ) j)
             (atResidue C B)).twisted (character C.root t) g x).val
           (∀ i : Fin nS, y.val i = H g (x.val.val (i - total χ ψ t (ofMul g)))) ∧
           ∀ {X : Type} [MulAction Γ X] (x₀ : X)
             (trans : ∀ z, ∃ h : Γ, h • x₀ = z)
             (stable : ∀ h : Γ, h • x₀ = x₀ ↔ total χ ψ t (ofMul h) = 0)
             (onto : Function.Surjective (total χ ψ t)),
             let q := orbitIndex (total χ ψ t) x₀ trans stable onto
             ∀ z, y.val (q z) = H g (x.val.val (q (g⁻¹ • z)))) ∧
    CheckedFrame.{uPlace,_,_,uS,uΛ,uZ,ut} C hm B (ν ψ) (f.toMonoidHom.comp d)
      (D.frameAt_compatible e B act) D₀.prime hS primitive D₀.size bound ha
      (multiplier C D₀ f hS primitive r d) (multiplier_reduce C D₀ f hS primitive r d bound)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 8000000 in
theorem from_points_finite (P : D₀.WeilLevels d) :
    CheckedPresentation C hm D₀ hS primitive complete d χ ψ lc bound rot := by
  unfold CheckedPresentation
  intro D f B₀ B
  obtain ⟨e,hEq,ha,act,columns,first⟩ :=
    comparison C D₀ hS primitive complete rot f χ lc d P
  refine ⟨e,ha,act,hEq,columns,first,?_,?_⟩
  · intro c t g
    refine ⟨residual_total C χ ψ B₀ t g,integral_total C χ ψ B₀ t g,?_⟩
    intro j
    exact ⟨universal_total C χ ψ B₀ t j g,
      fun n x => divisible_total C χ ψ B₀ t c j n g x,
      fun x => transport C D₀ hS primitive complete rot χ lc ψ B e act t j g x⟩
  · exact for_frame_finite C hm B (ν ψ) (f.toMonoidHom.comp d)
      (D.frameAt_compatible e B act) D₀.prime hS primitive D₀.size bound ha
      (multiplier C D₀ f hS primitive r d) (multiplier_reduce C D₀ f hS primitive r d bound)
      (multiplier_lc C D₀ f hS primitive r d (P.lc_multiplier r))

end FixedOrder

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 6000000 in
/-- A prime-power counterpart to the supplied prime-order norm_family.
The higher-order cyclic order action and compatible columns are constructed. -/
theorem norm_family_at_power_finite (P : D₀.WeilLevels d) :
    letI := tupleOrder C D₀ hS primitive E
    CheckedPresentation C hm D₀ hS primitive complete d χ ψ lc bound
      (tupleOrder_spec C D₀ hS primitive) := by
  letI := tupleOrder C D₀ hS primitive E
  exact from_points_finite C hm D₀ hS primitive complete d χ ψ lc bound
    (tupleOrder_spec C D₀ hS primitive) P

end Norm
end ECPoints.PrimePowerSwitch

#print axioms ECPoints.PrimePowerSwitch.norm_family_at_power_finite
