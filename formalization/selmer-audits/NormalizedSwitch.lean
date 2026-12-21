import PrimePowerSwitch
import Selmer.FrameCanonical

/-!
# Uniquely normalized presentation at cyclotomic prime-power order

This proof adapts FramePoints, FrameGenerator and FrameCanonical.
The input is a compatible geometric tower and its family of local sites.
The conditions on scalar traces, Euler characteristics and cohomology
are the original ones at the residual prime p.
-/

set_option autoImplicit false
noncomputable section
namespace ECPoints.PrimePowerSwitch
open Selmer Selmer.SwitchRing Selmer.SwitchRing.Frame
open Matrix Normalize Boundary ContinuousFibre KummerControl
variable {J k : Type} [CommRing J] [StarRing J] [Field k] [StarRing k] [TrivialStar k]
  {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
  {p exp nS m : ℕ} [NeZero nS] [IsDomain J] (C : Cyclo.Data J k nS) (hm : 0 < m)
  (a : Γ →* Matrix Two Two J) (ν : Γ →* Switches ι nS) (d : Γ →* J)

open KummerPreimage
variable [Finite k] {S : Type*} [Fintype S] {A : Sites Γ S} {N : Γ → Filter Γ}
  {O : ∀ v, A.D v → Filter (A.D v)}
  (Q : FixedDiagram A N O (reduce a (C.fJ m)) ν)
  (G : Diagram A (action a C.ρ) N O)
  {E : Type} [AddCommGroup E] {geom : Γ →* AddMonoid.End E}
  {W : KummerPreimage.Tower C.π (integral a) N geom} (c : W.Compatible)
  (hp : Irreducible p) (hS : nS = p^(exp+1))
  (primitive : IsPrimitiveRoot C.u nS) (size : Nat.card k = p)


open Filter Primitive Bar ResidualRows ScalarRealization ScalarRealization.Compact
  Subcomplex ContinuousTail Module ArithDual Duality
variable {r : ℕ} (bound : m ≤ nS.totient*r) (ha : HasDet a d)
  {ω : Γ →* ZMod (p^r)}
  {H : ScalarRealization.Conditions (smallChar C d) N}
  {K : ∀ v, ScalarRealization.Conditions ((smallChar C d).comp (A.loc v)) (O v)}
  {I : ∀ v, (K v).H2 →ₗ[k] k}
  {Λ Z t : Type*} [Group Λ] [Fintype t] [DecidableEq t]
  {q : Λ →* Γ} {M : Λ → Filter Λ} {inertia : Z → Subgroup Λ}
  {l : S → ℕ}
  (Y : WeilTower.Family c (atLevel C a ν m) (atResidue C a) Q G
    (transition C hm a ν d (digits_surjective C hp hS size)) (C.digits (digits_surjective C hp hS size)) hm l)
  (b : Basis t k (GlobalSelmer G))
  (sites : AllPlaces.Retained A O q M)
  [FiniteDimensional k (PlaceH1 (action a C.ρ) N)] [FiniteDimensional k (H2 G)]
  [∀ v, FiniteDimensional k (HAt A (action a C.ρ) O v)]
  [∀ v, FiniteDimensional k (LocalH2 G v)]


abbrev traceReduction := (C.residue hm).comp (traceScalar C hp hS primitive bound)

omit [StarRing k] [TrivialStar k] [NeZero nS] [Finite k] in
theorem small_from_det (det : ∀ g, traceScalar C hp hS primitive bound (ω g) = C.fJ m (d g))
    (g : Γ) : traceReduction C hm hp hS primitive bound (ω g) = smallChar C d g := by
  rw [traceReduction,RingHom.comp_apply,det]
  rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 9000000 in
theorem normalized_family (cover : AllPlaces.Cover q N M inertia)
    (large : 2 < p) (det : ∀ g, traceScalar C hp hS primitive bound (ω g) = C.fJ m (d g))
    (s : S) (silent : (G.pos s).u0 = ⊥)
    (lc : LC₁ N ω)
    (inj : Function.Injective (LinearMap.pi fun v =>
      ScalarRealization.res (A.loc v) H (K v) (G.loc v)))
    (roots : ∀ w, ArithInv.LocalRoots (traceReduction C hm hp hS primitive bound) (ω.comp (A.loc w))
      ((smallChar C d).comp (A.loc w)) (O w) p (p^(r-1)))
    (v : S) (z : MixedTrace.cycles (ω.comp (A.loc v)) (O v))
    (one : I v ((K v).cls ⟨_,MixedTrace.reduce_cycle (traceReduction C hm hp hS primitive bound)
      (small_from_det C hm d hp hS primitive bound det) v z⟩) = 1)
    (glcd : CD k N) (loccd : ∀ v, CD k (O v))
    (recip : ∀ x : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) x) = 0)
    (ex : Exact H K G.loc I) (hi : ∀ v, Function.Injective (I v))
    (dual : ∀ v, Function.Injective (localCup (G.action v) (K v)
      (f := form k) (fun g => small_sim C hm ν (digits_surjective C hp hS size) ha (A.loc v g))))
    (pt : Function.Injective (compactCup G (small_sim C hm ν (digits_surjective C hp hS size) ha)))
    (glEuler : finrank k (PlaceH1 (action a C.ρ) N) = finrank k (H2 G) + ∑ v, l v)
    (locEuler : ∀ v, finrank k (HAt A (action a C.ρ) O v) =
      2 * (finrank k (LocalH2 G v) + l v))
    (tate : ∀ v, finrank k (LocalH2 G v) ≤ finrank k (LinearMap.ker
      (FibreSubgroup.principal ((action a C.ρ).comp (A.loc v))))) :
    (p^exp < m → Function.Injective (specialize (ι := ι) (C.reduced_root m))) ∧
    ∃ trace : MixedTrace.Data A ω N O,
      trace.inv v z = 1 ∧
      (∀ T : MixedTrace.Data A ω N O, T.inv v z = 1 → T = trace) ∧
      ArithInv.Matches (K := K) trace (small_from_det C hm d hp hS primitive bound det) I ∧
      SimultaneousPower (inertia := inertia) C hm ν (digits_surjective C hp hS size) hp hS primitive bound trace
        (WeilTower.Family.charts Y) c (WeilTower.Family.places Y)
        b sites := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  have lift : ∀ v, Function.Surjective (ArithInv.reductionH1
      (ω := ω.comp (A.loc v)) (χ := (smallChar C d).comp (A.loc v))
      (θ := traceReduction C hm hp hS primitive bound)
      (fun g => small_from_det C hm d hp hS primitive bound det (A.loc v g)) (O v)) :=
    fun w => (roots w).surjective _ (K w).lc
  have control : ArithInv.Control (A := A) (traceReduction C hm hp hS primitive bound) ω H K :=
    ⟨small_from_det C hm d hp hS primitive bound det, lc, G.loc, inj, lift⟩
  have nat : ∀ x : k, ∃ j : ℕ, (j : k) = x := by
    have h : Nat.card k ≤ Nat.card (Fin p) := by
      rw [size,Nat.card_eq_fintype_card,Fintype.card_fin]
    intro x
    obtain ⟨j,hj⟩ := ((Cyclo.cast_injective hp (char_p C hS)).bijective_of_nat_card_le h).2 x
    exact ⟨j.val,hj⟩
  have step := ArithInv.Step.primePower hp (traceReduction C hm hp hS primitive bound) nat
  have onto : Function.Surjective (I v) := by
    intro x
    refine ⟨x • (K v).cls ⟨_,MixedTrace.reduce_cycle (traceReduction C hm hp hS primitive bound)
      (small_from_det C hm d hp hS primitive bound det) v z⟩,?_⟩
    rw [map_smul,one,smul_eq_mul,mul_one]
  obtain ⟨T,_,_,matchesI⟩ := control.construct_matching step I recip ex
    (pow_pos (Nat.pos_of_ne_zero hp.ne_zero) r) v (scalar_CD (K v) (loccd v)) onto
  obtain ⟨trace,hz,align⟩ := matchesI.normalize step v z one
  have nz : C.residue hm (traceScalar C hp hS primitive bound (trace.inv v z)) ≠ 0 := by
    rw [hz,map_one,map_one]
    exact one_ne_zero
  have duality := ArithDual.Cohomology.of_euler G
    (small_sim C hm ν (digits_surjective C hp hS size) ha) H K I glcd loccd recip ex hi dual pt l
    glEuler locEuler (WeilTower.Family.positive Y tate)
  have h := frame_family C hm ν (digits_surjective C hp hS size) hp hS primitive bound ha trace
    (WeilTower.Family.charts Y) c (WeilTower.Family.places Y)
    b sites cover large det s silent duality v z nz
  refine ⟨h.1,trace,hz,?_,align,h.2⟩
  have spans := control.spans_at step I recip ex (scalar_CD H glcd) v z one
  intro T ht
  exact spans.data_eq (MixedTrace.zmod (pow_pos (Nat.pos_of_ne_zero hp.ne_zero) r))
    T trace (ht.trans hz.symm)

end ECPoints.PrimePowerSwitch
