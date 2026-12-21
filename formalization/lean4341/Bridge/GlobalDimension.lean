import Bridge.ScalarCounts
import Mathlib.FieldTheory.Finite.Basic

/-!
# Global cohomological dimension from the scalar counts

This criterion only tests trivial coefficients on open subgroups
fixing the chosen prime-field character. The appeal to the
two-permutation criterion, instead of the full permutation criterion,
is essential. No assumed H³ vanishing or transfer theorem is used.

Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI.NumberTheory.Transcendence.Modularity.Def.LocalDuality.
Apache License 2.0. Modified to work with an untwisted Euler valuation
over a compact group after adjoining the prime-field character.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace ECPoints.Global
open OAI.NumberTheory.Transcendence Arith Arith.LocalCoh Modularity.Def Modularity.Def.LocalEP
open Function Representation Module Filter
open scoped Topology
attribute [local instance] factInterp

variable {p : Nat.Primes} {G : Type} [Group G] [TopologicalSpace G]
local notation "k" => ZMod p
local infix:25 " ⟶ " => IntertwiningMap
variable {w : G →* (ZMod p)ˣ}
variable {L M N : Type} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
  [Module (ZMod p) L] [Module (ZMod p) M] [Module (ZMod p) N]
  {ℓ : Representation (ZMod p) G L} {μ : Representation (ZMod p) G M}
  {ν : Representation (ZMod p) G N}

/-- Doubled global Euler characteristic with dimension correction.
This vanishes for a balanced representation but need not vanish on
each individual representation. -/
def defect (μ : Representation k G M) : ℤ := 2 * D 0 μ + (finrank k M : ℤ)

namespace ScalarCounts

variable {Q : Type} [Group Q] {q : G →* Q}

abbrev cost (p : Nat.Primes) (q : G →* Q) : ValuationOnReps p Q :=
  fun ρ => defect (ρ.comp q)

def infl (q : G →* Q) {ρ : Representation k Q M} {σ : Representation k Q N}
    (f : ρ ⟶ σ) : ρ.comp q ⟶ σ.comp q :=
  ⟨f.toLinearMap,fun g => f.isIntertwining' (q g)⟩

omit [TopologicalSpace G] in
theorem fixes (hk : q.ker ≤ w.ker) (P : Sylow p Q) :
    (P : Subgroup Q).comap q ≤ w.ker := by
  intro x hx
  obtain ⟨n,h⟩ := P.isPGroup' ⟨q x,hx⟩
  have eq : (q x) ^ p.val ^ n = 1 := congrArg Subtype.val h
  have hw : w (x ^ p.val ^ n) = 1 := hk (by rw [MonoidHom.mem_ker,map_pow,eq])
  rw [map_pow] at hw
  apply Units.ext
  have e := FiniteField.pow_card_pow n (w x).val
  rw [ZMod.card,← Units.val_pow_eq_pow_val,hw] at e
  exact e.symm

variable [IsTopologicalGroup G] [CompactSpace G] (C : ScalarCounts p w)
include C

theorem valuation (hq : IsLocallyConstant q) :
    IsValuationOnReps p Q (cost p q) where
  iso e := by
    have i := D_iso 0 (Representation.Equiv.mk e.toLinearEquiv
      (infl q e.toIntertwiningMap).isIntertwining')
    unfold cost defect
    rw [i,e.toLinearEquiv.finrank_eq]
  prod ρ σ := by
    have e := D_prod (show IsLocallyConstant (ρ.comp q) from hq.comp ρ)
      (show IsLocallyConstant (σ.comp q) from hq.comp σ)
      (C.both (hq.comp ρ)) (C.both (hq.comp σ)) 0
    unfold cost defect
    rw [show (ρ.prod σ).comp q = Representation.prod (ρ.comp q) (σ.comp q) from rfl,
      e,Module.finrank_prod]
    push_cast
    ring

theorem subadd (hq : IsLocallyConstant q) : SESLaw p Q (cost p q) (· ≤ ·) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ σ _ i π hi e hp
  have s : SES (infl q i) (infl q π) := ⟨hi,e,hp,hq.comp σ⟩
  obtain ⟨_,_⟩ := C.both s.left
  obtain ⟨_,_⟩ := C.both s.lc
  obtain ⟨_,_⟩ := C.both s.right
  have h := s.le 0
  unfold cost defect
  beta_reduce
  rw [s.dim]
  push_cast
  omega

variable [Finite Q]

omit [CompactSpace G] in
theorem perm_zero (hq : IsLocallyConstant q) (sur : Surjective q)
    (U : Subgroup Q) (h : U.comap q ≤ w.ker) :
    cost p q (perm k Q (Q ⧸ U)) = 0 := by
  let S := U.comap q
  let := MulAction.compHom (Q ⧸ U) q
  let o : Orbit S (Q ⧸ U) := {
    pt := (1 : Q)
    mem := fun g => by
      change q g ∈ U ↔ ((q g * 1 : Q) : Q ⧸ U) = (1 : Q)
      rw [mul_one,eq_comm,QuotientGroup.eq,inv_one,one_mul]
    trans := fun x => by
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨g,rfl⟩ := sur g
      exact ⟨g,congrArg _ (mul_one _)⟩
    op := hq U }
  have e : (perm k Q (Q ⧸ U)).comp q = permute (scalar p G) (Q ⧸ U) := by
    ext g f x
    change f ((q g)⁻¹ • x) = f (q g⁻¹ • x)
    rw [map_inv]
  obtain ⟨⟨hz,_⟩,hs⟩ := C.test S o.op h
  have : Finite (Z (rest (scalar p G) S)) := hz
  have lc : IsLocallyConstant (scalar p G) := IsLocallyConstant.const _
  let := Fintype.ofFinite (Q ⧸ U)
  have hd : finrank k (Q ⧸ U → k) = S.index := by
    rw [o.index,Nat.card_eq_fintype_card,Module.finrank_pi]
  unfold cost defect
  rw [e,o.defect lc,Nat.mul_zero,hd]
  exact hs

theorem upgrade (hq : IsLocallyConstant q) (sur : Surjective q) (hk : q.ker ≤ w.ker) :
    SESLaw p Q (cost p q) (· = ·) := by
  let P : Sylow p Q := Classical.arbitrary _
  intro L M N _ _ _ _ _ _ _ _ _ ℓ μ ν i π hi he hp
  exact Permutation.additive (d := cost p q) P (C.valuation hq) (C.subadd hq)
    (C.perm_zero hq sur _ hk) (C.perm_zero hq sur _ (fixes hk P)) i π hi he hp

theorem coset_zero [Finite M] (hq : IsLocallyConstant q) (sur : Surjective q)
    (hk : q.ker ≤ w.ker) (P : Sylow p Q) (ρ : Representation k Q M) :
    cost p q (permute ρ (Q ⧸ (P : Subgroup Q))) = 0 :=
  Permutation.coset_zero _ P.isPGroup' (C.valuation hq) (C.subadd hq)
    (C.perm_zero hq sur _ hk) (C.perm_zero hq sur _ (fixes hk P)) ρ


omit C [IsTopologicalGroup G] [CompactSpace G] in
theorem on_lift [Finite M] (S : Subgroup G) [S.Normal] (hm : S ≤ μ.ker) :
    cost p (QuotientGroup.mk' S) (QuotientGroup.lift S μ hm) = defect μ := by
  have e : (QuotientGroup.lift S μ hm).comp (QuotientGroup.mk' S) = μ := by ext; rfl
  unfold cost
  rw [e]

omit C [CompactSpace G] in
theorem lc_mk (S : Subgroup G) [S.Normal] (ho : IsOpen (S : Set G)) :
    IsLocallyConstant (QuotientGroup.mk' S) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have h : ∀ᶠ x in 𝓝 g, g⁻¹*x ∈ S :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      (ho.eventually_mem (show g⁻¹*g ∈ S by simp))
  filter_upwards [h] with x e
  exact (QuotientGroup.eq.mpr e).symm

variable [Finite L] [Finite M] [Finite N]
variable {i : ℓ ⟶ μ} {π : μ ⟶ ν}

theorem additive (s : SES i π) : D 0 μ = D 0 ℓ + D 0 ν := by
  let S := μ.ker ⊓ w.ker
  have ho : IsOpen (S : Set G) := (op_ker s.lc).inter (C.lc {1})
  have := S.quotient_finite_of_isOpen ho
  have hq := lc_mk S ho
  have hk : (QuotientGroup.mk' S).ker ≤ w.ker := by
    rw [QuotientGroup.ker_mk']
    exact inf_le_right
  have he := C.upgrade hq QuotientGroup.mk_surjective hk
    (lower S i (inf_le_left.trans (ker_inj s.inj)) inf_le_left)
    (lower S π inf_le_left (inf_le_left.trans (ker_surj s.surj)))
    s.inj s.exact s.surj
  beta_reduce at he
  rw [on_lift,on_lift,on_lift] at he
  unfold defect at he
  rw [s.dim] at he
  push_cast at he
  omega

theorem rightExact : RightExact k G := by
  intro M N _ _ _ _ _ _ μ ν π lc hπ
  have s := ker_seq lc hπ
  obtain ⟨_,_⟩ := C.both s.left
  obtain ⟨_,_⟩ := C.both s.lc
  obtain ⟨_,_⟩ := C.both s.right
  exact (s.eq_iff 0).mp (C.additive s)

/-- The full higher-degree vanishing assertion used by the Selmer archive. -/
theorem cd : Selmer.ArithDual.CD k (𝓝 : G → Filter G) :=
  cd_of_rightExact C.rightExact

end ScalarCounts
end ECPoints.Global

#print axioms ECPoints.Global.ScalarCounts.cd
#print axioms ECPoints.Global.ScalarCounts.coset_zero
