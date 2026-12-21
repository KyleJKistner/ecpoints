import Bridge.PowerLocalOne
import Selmer.GoodPlaceLocal
import Selmer.GeoRankGrowth

/-!
# Positive local classes from a scalar inertia action

If an inertia difference is π^s times a unit, every π-primary torsion
class in integral H¹ is killed by π^s. In a rank-zero local Kummer
presentation, the integral subgroup is exactly this torsion subgroup.
This gives a formula on *all* residual representatives of the positive
image, without an assumption on the infinite Kummer condition.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
namespace ECPoints.PowerLocal
open Selmer Bar KummerControl KummerPreimage FibreSubgroup

section Abstract
variable {G R T : Type*} [Group G] [CommRing R] [AddCommGroup T] [Module R T]
  {π : R} {N : G → Filter G} {L : G →* Module.End R T}
  (A : KummerControl.Lattice π L N)
  {s : ℕ} {τ : G} {u : R} (hu : IsUnit u)
  (inertia : ∀ x, L τ x - x = u • π^s • x)

include hu inertia in
/-- A scalar inertia difference puts a uniform bound on the denominator
of *any* torsion class, even when the local Kummer group has free part. -/
theorem bounded_denominator (z : Z π L N) {e : ℕ}
    (h : π^e • (B π L N).mkQ z = 0) : ∃ x, A.delta x = π^s • z := by
  rw [← map_smul] at h
  obtain ⟨y,hy⟩ := (A.kernel _).mp h
  have hτ : u • π^s • y = π^e • z.val τ := (inertia y).symm.trans
    (congrArg (fun w : Z π L N => w.val τ) hy)
  obtain ⟨v,hv⟩ := hu.exists_left_inv
  let x := v • z.val τ
  have hx : π^e • x = π^s • y := by
    unfold x
    rw [smul_comm,← hτ,← mul_smul,hv,one_smul]
  refine ⟨x,?_⟩
  have he : π^e • A.delta x = π^e • π^s • z := by
    rw [← map_smul,hx,map_smul,hy,smul_comm]
  exact Subtype.ext (funext fun g => power_injective A.regular e
    (congrArg (fun w : Z π L N => w.val g) he))

variable {X Y S V : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [CommRing S] [AddCommGroup V] [Module S V] {L' : G →* Module.End S V}
  {P : Submodule R (H π L N)} {D : Presentation P X Y}
  (U : D.Lift A) (Q : Level π 1 L L')
  (torsion : ∀ w ∈ P, ∃ e : ℕ, π^e • w = 0)

include hu inertia torsion in
/-- Correct a reduced integral lift by an integral coboundary so that its
reduction agrees with the prescribed residual cocycle on the nose. -/
theorem positive_representatives (z : cycles L' N) :
    (boundaries L' N).mkQ z ∈ LinearMap.range (positiveMap (U.positive Q)) ↔
      ∃ x c, A.delta x = π^s • c ∧ Q.mapZ N c = z := by
  rw [U.image Q]
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨a,rfl⟩ := (B π L N).mkQ_surjective w
    obtain ⟨_,hk⟩ := torsion _ hw
    obtain ⟨x,hx⟩ := bounded_denominator A hu inertia a hk
    rw [Q.mapH_apply] at he
    obtain ⟨v,hv⟩ := (class_eq z (Q.mapZ N a)).mp he.symm
    obtain ⟨t,rfl⟩ := Q.onto v
    refine ⟨x + π^s • t,a + A.delta t,?_,?_⟩
    · rw [map_add,map_smul,hx,smul_add]
    · rw [map_add]
      apply Subtype.ext
      change (Q.mapZ N a).val + Q.p ∘ d0 L t = z.val
      rw [Q.principal_map,hv,add_sub_cancel]
  · rintro ⟨x,c,hx,rfl⟩
    refine ⟨(B π L N).mkQ c,D.saturated_pow s _ ?_,rfl⟩
    rw [← map_smul,← hx,A.principal_zero]
    exact P.zero_mem

variable {D' E : Type*} [AddCommGroup D'] [Module R D'] [AddCommGroup E]
  {J : G →* Module.End R D'} {M : G →* AddMonoid.End E}
  {W : Tower π L N M} {B' : Embedding J M} {P' : W.Points B'}
  (Δ : P'.Decomposition) (rank : Fintype.card Δ.U = 0)

include Δ rank in
theorem rank_zero_torsion : ∀ w ∈ P'.subgroup, ∃ e : ℕ, π^e • w = 0 := by
  intro w hw
  let z : P'.subgroup := ⟨w,hw⟩
  have he : π^Δ.threshold • z = 0 := by
    apply Δ.e.injective
    rw [map_smul,map_zero]
    refine Prod.ext (funext fun i => (Fintype.card_eq_zero_iff.mp rank).elim i) ?_
    exact Δ.torsion_killed le_rfl (Δ.e z).2
  exact ⟨Δ.threshold,congrArg Subtype.val he⟩

include A in
/-- Divisibility of the difference at Frobenius and inertia implies
divisibility everywhere, by continuity at the same finite precision. -/
theorem divisible_of_generates {I : Subgroup G} {f : G}
    (gen : GoodPlace.Generates N I f) (s : ℕ) (x : T)
    (hf : ∃ y, d0 L x f = π^s • y)
    (hi : ∀ u ∈ I, ∃ y, d0 L x u = π^s • y) :
    ∃ c, A.delta x = π^s • c := by
  apply A.divide s
  have h (m : ℕ) (u : G) (hu : u ∈ I) : ∃ y, d0 L x (f^m*u) = π^s • y := by
    induction m with
    | zero => rw [pow_zero,one_mul]; exact hi u hu
    | succ m ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨z,hz⟩ := hf
      refine ⟨L f y + z,?_⟩
      rw [pow_succ',mul_assoc,smul_add,← map_smul,← hy,← hz]
      rw [d0,d0,d0,map_mul,map_sub]
      change L f (L (f^m*u) x) - x = L f (L (f^m*u) x) - L f x + (L f x - x)
      abel
  intro g
  obtain ⟨m,u,hu,y,hy⟩ := gen g _ (A.continuous x g s)
  obtain ⟨z,hz⟩ := h m u hu
  refine ⟨z-y,?_⟩
  change d0 L x g = _
  change d0 L x (f^m*u) - d0 L x g = π^s • y at hy
  rw [smul_sub,← hy,← hz,sub_sub_cancel]

end Abstract

open Cyclo WidthTwo ContinuousFibre

section Evaluations
variable {p a j nS : ℕ} [Fact p.Prime]
  {J : Type*} [CommRing J] [StarRing J] [IsDomain J]
  (C : Cyclo.Data J (ZMod p) nS)
  (hN : nS = p^(a+1)) (prim : IsPrimitiveRoot C.u nS) (odd : 3 ≤ p) (hj : j ≤ a)
  {G : Type*} [Group G] {N : G → Filter G}
  {L : G →* Module.End J (Fin 2 → J)}
  {L' : G →* Module.End (ZMod p) (Fin 2 → ZMod p)}
  {I : Subgroup G} (f τ : G) (gen : GoodPlace.Generates N I f)
  (Q : Level C.π 1 L L') (proj : ∀ x, Q.p x = C.ρ ∘ x)
  (ram : ∀ u ∈ I, ∃ b : ℕ, ∀ x, L u x = star C.u ^ (p^j*b) • x)
  (tame : ∀ x, L τ x = star C.u ^ (p^j) • x)

/-- Evaluation of residual representatives, with the coordinate order
of WidthTwo.Local. -/
def read (z : cycles L' N) : Local (ZMod p) :=
  ((z.val f 0,z.val f 1),(z.val τ 0,z.val τ 1))

def positivePairs (P : Positive L' N) : Set (Local (ZMod p)) :=
  {v | ∃ z : cycles L' N, (boundaries L' N).mkQ z ∈ LinearMap.range (positiveMap P) ∧
    read f τ z = v}

include hN prim odd hj tame in
theorem inertia_difference : ∃ u : J, IsUnit u ∧ ∀ x, L τ x - x = u • C.π^(p^j) • x := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨d,hd,_,hu⟩ := leading_unit C hN prim odd hj 1 hp.not_dvd_one
  rw [mul_one] at hd
  refine ⟨d,hu,fun x => ?_⟩
  rw [tame,smul_comm d,← mul_smul,← hd,sub_smul,one_smul]

include hN prim odd hj ram in
theorem inertia_divides (u : G) (hu : u ∈ I) (x : Fin 2 → J) :
    ∃ y, d0 L x u = C.π^(p^j) • y := by
  obtain ⟨b,hb⟩ := ram u hu
  obtain ⟨d,hd,_⟩ := (Leading.value_iff C hN prim odd hj b 1 1
    (by rw [sub_self]; exact dvd_zero _) (-(b : ZMod p))).mpr (by simp)
  rw [mul_one] at hd
  refine ⟨d • x,?_⟩
  rw [d0,hb,← mul_smul,hd,sub_smul,one_smul]

omit [IsDomain J] in
theorem digits_iff {s : ℕ} (w : Fin 2 → J) (v : ZMod p × ZMod p) :
    Digit C s (w 0) v.1 ∧ Digit C s (w 1) v.2 ↔
      ∃ y : Fin 2 → J, w = C.π^s • y ∧ (C.ρ (y 0), C.ρ (y 1)) = v := by
  constructor
  · rintro ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
    refine ⟨![x,y],?_,Prod.ext ex ey⟩
    funext k
    fin_cases k
    · exact hx.symm
    · exact hy.symm
  · rintro ⟨y,rfl,rfl⟩
    exact ⟨⟨y 0,rfl,rfl⟩,⟨y 1,rfl,rfl⟩⟩

variable {E D : Type*} [AddCommGroup E] [AddCommGroup D] [Module J D]
  {H : G →* Module.End J D} {M : G →* AddMonoid.End E}
  {W : Tower C.π L N M} {B' : Embedding H M} {P : W.Points B'}
  (Δ : P.Decomposition) (rank : Fintype.card Δ.U = 0)
  (F : (Fin 2 → J) → (Fin 2 → J)) (n : ℕ)
  (frob : ∀ x, L f x = star C.u ^ n • F x)

include hN prim odd hj gen proj ram tame rank frob in
/-- The archive's actual positive image, evaluated on representatives,
is exactly the paired boundary calculation. Only the untwisted Frobenius
transport F enters the right-hand side. -/
theorem positive_pairs :
    positivePairs f τ (Δ.positive Q) =
      {v | Boundary₂ C (p^j) n F id v} := by
  obtain ⟨u,hu,ht⟩ := inertia_difference C hN prim odd hj τ tame
  have rep := positive_representatives P.lattice hu ht Δ.lifts Q (rank_zero_torsion Δ rank)
  have pair (x : Fin 2 → J) (v : Local (ZMod p)) :
      (Digit C (p^j) (star C.u ^ n * F x 0 - x 0) v.1.1 ∧
       Digit C (p^j) (star C.u ^ n * F x 1 - x 1) v.1.2 ∧
       Leading.Value C (p^j) 1 (x 0) (id x 0) v.2.1 ∧
       Leading.Value C (p^j) 1 (x 1) (id x 1) v.2.2) ↔
      (∃ y, d0 L x f = C.π^(p^j) • y ∧ (C.ρ (y 0),C.ρ (y 1)) = v.1) ∧
      (∃ y, d0 L x τ = C.π^(p^j) • y ∧ (C.ρ (y 0),C.ρ (y 1)) = v.2) := by
    rw [← digits_iff,← digits_iff,d0,d0,frob,tame,← and_assoc]
    simp only [Leading.Value,mul_one,Digit,id_eq,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ext v
  simp only [positivePairs,Set.mem_ofPred_eq,Boundary₂,pair]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,c,hc,rfl⟩ := (rep z).mp hz
    have he (g : G) : d0 L x g = C.π^(p^j) • c.val g :=
      congrArg (fun a : Z C.π L N => a.val g) hc
    refine ⟨x,⟨c.val f,he f,?_⟩,⟨c.val τ,he τ,?_⟩⟩
    · change _ = (Q.p (c.val f) 0,Q.p (c.val f) 1)
      rw [proj]; rfl
    · change _ = (Q.p (c.val τ) 0,Q.p (c.val τ) 1)
      rw [proj]; rfl
  · rintro ⟨x,⟨y,hy,ey⟩,⟨t,ht',et⟩⟩
    obtain ⟨c,hc⟩ := divisible_of_generates P.lattice gen (p^j) x ⟨y,hy⟩
      (fun u hu => inertia_divides C hN prim odd hj ram u hu x)
    have he (g : G) : d0 L x g = C.π^(p^j) • c.val g :=
      congrArg (fun a : Z C.π L N => a.val g) hc
    have ef : c.val f = y := power_injective P.lattice.regular _ ((he f).symm.trans hy)
    have eτ : c.val τ = t := power_injective P.lattice.regular _ ((he τ).symm.trans ht')
    refine ⟨Q.mapZ N c,(rep _).mpr ⟨x,c,hc,rfl⟩,Prod.ext ?_ ?_⟩
    · change (Q.p (c.val f) 0,Q.p (c.val f) 1) = _
      rw [proj,ef]; exact ey
    · change (Q.p (c.val τ) 0,Q.p (c.val τ) 1) = _
      rw [proj,eτ]; exact et

end Evaluations
end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.positive_pairs
