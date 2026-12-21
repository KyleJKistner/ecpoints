import Bridge.OrbitFlag

/-!
# A single permutation coefficient suffices at enlarged support

The scalar coefficient on X = Δ/P has a weighted symmetric pairing.
A fixed vector for the Sylow subgroup, transported around the orbit,
gives the two arrows of the self-extension. The two ordinary tests
of §6.2 imply traced compact injectivity for the full coset power.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 9600

namespace ECPoints.Global.SylowPower
open OAI.NumberTheory.Transcendence Modularity.Def Modularity.Def.LocalEP
open Selmer Primitive Boundary ResidualRows ContinuousFibre ContinuousTail
  ScalarRealization ScalarRealization.Compact Subcomplex ArithDual
open Function Module Representation
open scoped Topology
attribute [local instance] factInterp

variable {p : Nat.Primes} {Γ Q V S : Type} [Group Γ] [Group Q] [Finite Q]
  [AddCommGroup V] [Module (ZMod p) V] [Finite V]
  {μ : Representation (ZMod p) Γ V} {χ : Γ →* ZMod p}
  (φ : Γ →* Q) (P : Sylow p Q)
local notation "k" => ZMod p
local notation "X" => Q ⧸ (P : Subgroup Q)
local notation "R" => Subgroup.comap φ (P : Subgroup Q)

omit [Finite Q] in
theorem fixed_vector (sur : Surjective φ) (hm : φ.ker ≤ μ.ker) (dim : finrank k V = 2) :
    ∃ v : V, v ≠ 0 ∧ ∀ g : R, μ g.val v = v := by
  let j := QuotientGroup.quotientKerEquivOfSurjective φ sur
  let ρ : Representation k Q V := (QuotientGroup.lift φ.ker μ hm).comp j.symm.toMonoidHom
  have e (g : Γ) : ρ (φ g) = μ g := by
    change (QuotientGroup.lift φ.ker μ hm) (j.symm (j g)) = μ g
    rw [j.symm_apply_apply]
    rfl
  let := MulAction.compHom V (ρ.comp (P : Subgroup Q).subtype)
  have hd : p.val ∣ Nat.card V := by
    rw [Module.natCard_eq_pow_finrank (K := k),Nat.card_zmod,dim]
    exact dvd_pow_self _ (by decide)
  obtain ⟨v,hv,ne⟩ := P.isPGroup'.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hd
    (a := 0) (fun g => map_zero (ρ g.val))
  refine ⟨v,ne.symm,fun g => ?_⟩
  rw [← e]
  exact hv ⟨φ g.val,g.property⟩

omit [Finite Q] in
theorem scalar_fixed (hχ : φ.ker ≤ χ.ker) (g : R) : χ g.val = 1 := by
  obtain ⟨n,hn⟩ := P.isPGroup' ⟨φ g.val,g.property⟩
  have e : χ (g.val ^ p.val ^ n) = 1 := hχ (by
    rw [MonoidHom.mem_ker,map_pow]; exact congrArg Subtype.val hn)
  rw [map_pow] at e
  have h := FiniteField.pow_card_pow n (χ g.val)
  rw [ZMod.card] at h
  exact h.symm.trans e

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {A : Sites Γ S} [∀ v, TopologicalSpace (A.D v)] [∀ v, IsTopologicalGroup (A.D v)]
  (G : Diagram A μ (𝓝) (fun _ => 𝓝))
  (lc : IsLocallyConstant φ)

def orbit (sur : Surjective φ) :
    let := MulAction.compHom X φ
    Orbit R X := by
  let := MulAction.compHom X φ
  exact {
    pt := (1 : Q)
    mem := fun g => by
      change φ g ∈ (P : Subgroup Q) ↔ ((φ g * 1 : Q) : X) = (1 : Q)
      rw [mul_one,eq_comm,QuotientGroup.eq,inv_one,one_mul]
    trans := fun x => by
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨g,rfl⟩ := sur g
      exact ⟨g,congrArg _ (mul_one _)⟩
    op := lc (P : Subgroup Q) }

omit [IsTopologicalGroup Γ] [Finite Q] in
include lc in
theorem weights (sur : Surjective φ) (hm : φ.ker ≤ μ.ker) (hχ : φ.ker ≤ χ.ker)
    (dim : finrank k V = 2) :
    let := MulAction.compHom X φ
    ∃ (w : X → k) (e : X → V), (∀ x, w x ≠ 0) ∧ (∀ x, e x ≠ 0) ∧
      (∀ g : Γ, ∀ x, χ g * w (g⁻¹ • x) = w x) ∧
      (∀ g : Γ, ∀ x, μ g (e (g⁻¹ • x)) = e x) := by
  let := MulAction.compHom X φ
  let o : Orbit R X := orbit φ P lc sur
  obtain ⟨v,hv,fix⟩ := fixed_vector φ P sur hm dim
  refine ⟨fun x => χ (o.t x),fun x => μ (o.t x) v,fun x => ((Group.isUnit _).map χ).ne_zero,
    fun x h => hv ?_,fun g x => ?_,fun g x => ?_⟩
  · have h' := congrArg (μ (o.t x)⁻¹) h
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,map_zero] at h'
    exact h'
  · rw [← map_mul,← o.move,map_mul,scalar_fixed φ P hχ,mul_one]
  · rw [← Module.End.mul_apply,← map_mul,← o.move,map_mul,Module.End.mul_apply,fix]


/-- The auxiliary scalar permutation diagram. -/
def small : Diagram A (power φ P (scalar p Γ)) (𝓝) (fun _ => 𝓝) :=
  auxiliary φ P
    { mul := G.mul
      local_mul := G.local_mul
      loc := G.loc
      act := fun _ => Filter.Eventually.of_forall fun _ => rfl
      pos := fun _ => Positive.silent _ _ } lc

variable [Fintype (Q ⧸ (P : Subgroup Q))] [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {f : Translation.Form (ZMod p) V}
  (s : ∀ g x y, f.pair (μ g x) (μ g y) = χ g * f.pair x y)
  (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V) (pair : ∀ x y, B x y = f.pair x y)

omit [Finite V] [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
include pair in
theorem alternating (odd : (2 : k) ≠ 0) (x : V) : B x x = 0 := by
  rw [pair]
  have h : f.pair x x = -f.pair x x := by simpa only [star_trivial] using f.skew x x
  exact (mul_eq_zero.mp (show (2:k) * f.pair x x = 0 by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact h)).resolve_left odd

variable [Fintype S] (ℓ : S → Nat.Primes) (b : ∀ v, Local.FieldBase p (ℓ v) (A.D v))
  (agree : ∀ v g, χ (A.loc v g) = ((b v).w g).val)
  (H : Conditions χ (𝓝)) (K : ∀ v, Conditions (χ.comp (A.loc v)) (𝓝))
  (I : ∀ v, (K v).H2 →ₗ[ZMod p] ZMod p)
  (recip : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) a) = 0)
  (hi : ∀ v, Injective (I v))

include pair agree hi in
theorem enlarged (sur : Surjective φ) (hm : φ.ker ≤ μ.ker) (hχ : φ.ker ≤ χ.ker)
    (dim : finrank k V = 2) (odd : (2:k) ≠ 0)
    (ordinary : Flag.Ordinary (small φ P G lc)) :
    Injective (traced (auxiliary φ P G lc) (Data.ofLocal A H K G.loc I recip).base_descends
      (scale φ P s)) := by
  let := MulAction.compHom X φ
  obtain ⟨w,e,nz,hne,move,he⟩ := weights φ P lc sur hm hχ dim
  have sim := pair_sim B s pair
  have act : IsLocallyConstant (permute μ X) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr (auxiliary φ P G lc).act
  exact Flag.trace_at_sites (small φ P G lc) (auxiliary φ P G lc) ℓ b agree
    (Weights.perfect w nz) (Weights.symmetric w nz) (Weights.scale w nz move)
    (scale φ P s) (Diagonal.perfect X B) (Diagonal.agrees X B f pair) H K I recip hi
    (Weights.incl e he) (Weights.proj w move e he B sim)
    (Weights.adjoint w nz move e he B sim pair)
    (Weights.ses w nz move e hne he B sim dim (alternating B pair odd) act) ordinary

include pair agree recip hi in
theorem large_raw (sur : Surjective φ) (hm : φ.ker ≤ μ.ker) (hχ : φ.ker ≤ χ.ker)
    (dim : finrank k V = 2) (odd : (2:k) ≠ 0)
    (ordinary : Flag.Ordinary (small φ P G lc)) :
    InjectivePower φ P G lc s := by
  intro x y h
  apply enlarged φ P G lc s B pair ℓ b agree H K I recip hi sur hm hχ dim odd ordinary
  exact LinearMap.ext fun z => congrArg
    (traceClass (Data.ofLocal A H K G.loc I recip).base_descends)
    (LinearMap.congr_fun h z)

end ECPoints.Global.SylowPower

#print axioms ECPoints.Global.SylowPower.enlarged
#print axioms ECPoints.Global.SylowPower.large_raw
