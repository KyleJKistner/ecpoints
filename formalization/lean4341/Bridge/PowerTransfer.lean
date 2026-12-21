import Bridge.TupleCyclotomic

/-!
# Character transfer for finite quotients of arbitrary cyclotomic order

Work with the scalar differential on the target ring itself. The only
inputs in the cochain step are its exponent, the chosen primitive
character and the true local cyclotomic multiplier.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 140000
namespace ECPoints.Global.PrimitivePair
open Selmer Bar Primitive KummerPreimage Function Filter Topology
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open OAI.NumberTheory.Transcendence Modularity Arith Arith.LocalCoh
open ECPoints.Curve ECPoints.Local.Unramified
open ECPoints.PadicChart TupleLevel Twist.Higher
open scoped Classical

section General
variable {J k : Type} [CommRing J] [StarRing J] [Field k] [Finite k]
    {N : ℕ} (C : Cyclo.Data J k N) (m : ℕ)
local notation "r" => C.fJ (m+1) C.π
local notation "S" => C.R (m+1)

omit [Finite k] in
lemma socle (s : S) (hs : s ≠ 0) : s ∣ star ((r)^m) := by
  have h (a : S) : IsUnit a ∨ (r) ∣ a := by
    by_cases ha : C.residue (Nat.succ_pos m) a = 0
    · exact Or.inr ((C.residue_kernel _ a).mp ha)
    exact Or.inl ((C.unit_iff _ a).mpr ha)
  have hd : star s ∣ (r)^m := by
    refine (Coeff.dichotomy (r) h m (star s)).resolve_right ?_
    rw [(C.pow_zero_iff _ _).mpr (le_refl _),zero_dvd_iff]
    exact fun he => hs (by rw [← star_star s,he,star_zero])
  obtain ⟨z,hz⟩ := hd
  exact ⟨star z,by rw [hz,star_mul,star_star,mul_comm]⟩

lemma perfect {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : (S) →+ Additive Kˣ) (hf : f (star ((r)^m)) ≠ 0) :
    Function.Bijective (Coeff.translate f) := by
  apply perfect_of_separates
  intro s h
  by_contra hs
  obtain ⟨z,hz⟩ := socle C m s hs
  apply hf
  rw [hz,mul_comm]
  exact h z
end General

variable (p q : Nat.Primes) (m : ℕ)
local notation "G" => GLoc q
local notation "K" => Arith.Local.Qpbar q

lemma ring_annihilator {J : Type} [CommRing J] [StarRing J]
    {N : ℕ} (C : Cyclo.Data J (ZMod p.val) N) : (↑(p.val^m : ℕ) : C.R m) = 0 := by
  have hp : C.π ∣ (p.val : J) := (C.kernel _).mp (by rw [map_natCast,ZMod.natCast_self])
  rw [← map_natCast (C.fJ m)]
  exact (C.ker m _).mpr (by rw [Nat.cast_pow]; exact pow_dvd_pow_of_dvd hp m)

variable {S : Type} [CommRing S] [Finite S]
    (kill : (↑(p.val^m : ℕ) : S) = 0) (ψ : GLoc q →* S)
    (agree : ∀ g, ψ g = ↑(omega p q m g).val)
    (f : S →+ Additive (Arith.Local.Qpbar q)ˣ)

include kill agree in
omit [Finite S] in
lemma char_action (g : G) (s : S) :
    (Characters.action p q g).comp (Coeff.translate f s) = Coeff.translate f (ψ g * s) := by
  apply AddMonoidHom.ext
  intro t
  have hf : (f (t*s)).toMul ^ (p.val^m) = 1 := by
    change ((p.val^m : ℕ) • f (t*s)).toMul = 1
    rw [← map_nsmul,nsmul_eq_mul,kill,zero_mul,map_zero]
    rfl
  rw [AddMonoidHom.comp_apply,Coeff.translate_apply,Coeff.translate_apply,
    mul_left_comm,agree,← nsmul_eq_mul,map_nsmul]
  exact congrArg Additive.ofMul (action_unit p q m g (f (t*s)).toMul hf)

include kill agree in
theorem transfer (bij : Function.Bijective (Coeff.translate f))
    (v : G → G → S) (each : ∀ s, Coboundary p q (fun g h => (f (s * v g h)).toMul)) :
    ∃ a : G → S, IsLocallyConstant a ∧ ∀ g h, ψ g * a h - a (g*h) + a g = v g h := by
  obtain ⟨c,hc,he⟩ := Characters.coherent p q (fun g h => Coeff.translate f (v g h)) each
  let d := AddEquiv.ofBijective (Coeff.translate f) bij
  let a : G → S := d.symm ∘ c
  have hd (g) : Coeff.translate f (a g) = c g := d.apply_symm_apply _
  refine ⟨a,hc.comp d.symm,fun g h => bij.1 ?_⟩
  rw [map_add,map_sub,← char_action p q m kill ψ agree,hd,hd,hd]
  have hz := congrFun (congrFun he g) h
  refine Eq.trans ?_ hz
  unfold Characters.d1
  exact (add_comm _ _).trans (add_sub_assoc _ _ _).symm
end ECPoints.Global.PrimitivePair

#print axioms ECPoints.Global.PrimitivePair.transfer
#print axioms ECPoints.Global.PrimitivePair.perfect
