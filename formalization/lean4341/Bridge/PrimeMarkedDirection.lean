import Bridge.PrimeMarkedMatching

/-!
# From an embedding to the actual two marked characters

The finite direction equals the difference of the conductor characters.
The same criterion can be checked at the canonical North embedding,
because the characters have abelian target. Changing embeddings to choose
the amplitudes only affects the selected silent primes.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.Marked
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp
variable {s t : Set Nat.Primes} {p : Nat.Primes}


open ECPoints.Global.NorthBridge Selmer.KummerAction
open Selmer.CochainLift Selmer.ActionSwitch
variable {Γ F : Type} [Field F] [Group Γ]
  {π : GKS (supQ s) →* Γ} {D : Roots (ZMod p) F} {L : Γ →* (F →+* F)}

open NumberField
namespace FieldModel
variable {q : Nat.Primes}

variable {M : Marks s} {old : Finset s}

open Additive
open scoped Fin.CommRing

def amplitude (p : Nat.Primes) (e : Embeddings) (q : Nat.Primes) :=
  orientation p (NorthBridge.shift q (e q))

theorem shift_unique (q : Nat.Primes) (i : qbar →+* Qpbar q) (a : North.GQ)
    (h : embedding q a = i) : NorthBridge.shift q i = a := by
  apply absolute.injective
  apply AlgEquiv.ext
  intro x
  apply (point q).injective
  exact DFunLike.congr_fun ((shift_spec q i).trans h.symm) x

theorem amplitude_point (p q : Nat.Primes) : amplitude p point q = -1 := by
  have h : embedding q 1 = point q := by rw [embedding,map_one]; rfl
  rw [amplitude,shift_unique _ _ _ h,orientation_one]

theorem with_amplitudes (p : Nat.Primes) (U : Set Nat.Primes) (b : Nat.Primes → (ZMod p)ˣ) :
    ∃ e : Embeddings, (∀ q ∈ U, amplitude p e q = b q) ∧ (∀ q ∉ U, e q = point q) := by
  choose a ha using fun q => orientation_onto p (b q)
  let e : Embeddings := fun q => if q ∈ U then embedding q (a q) else point q
  refine ⟨e,fun q hq => ?_,fun q hq => by simp [e,hq]⟩
  have h : embedding q (a q) = e q := by simp [e,hq]
  rw [amplitude,shift_unique _ _ _ h,ha]

theorem loc_conj (e : Embeddings) (s : Set Nat.Primes) (q : Nat.Primes)
    (g : GQp q) :
    let u := NorthBridge.π s (NorthBridge.shift q (e q))
    loc e s q g = u⁻¹ * loc point s q g * u := by
  have he := congrArg (Detection.pi s) (shifted_loc q (e q) g).symm
  let a := NorthBridge.shift q (e q)
  change loc e s q g = NorthBridge.π s (a⁻¹ * North.loc q g * a) at he
  rw [map_mul,map_mul,map_inv] at he
  exact he.trans (congrArg (fun u => (NorthBridge.π s a)⁻¹ * u * NorthBridge.π s a) (loc_square s q g))

theorem character_loc (e : Embeddings) (s : Set Nat.Primes) (q : Nat.Primes)
    {T : Type} [AddCommGroup T] (c : Additive (GKS (supQ s)) →+ T) (g : GQp q) :
    c (ofMul (loc e s q g)) = c (ofMul (loc point s q g)) := by
  have he := loc_conj e s q g
  dsimp only at he
  rw [he,ofMul_mul,ofMul_mul,ofMul_inv,map_add,map_add,map_neg]
  abel

namespace Packet
variable (P : Packet π p M old) (e : Embeddings)

def leftChar : Additive (GKS (supQ s)) →+ Fin p :=
  Mark.etaAt (P.split M.q₀ (Or.inr (Or.inl rfl))) (amplitude p e M.q₀.val) M.q₀.property

def rightChar : Additive (GKS (supQ s)) →+ Fin p :=
  Mark.etaAt (P.split M.q₁ (Or.inr (Or.inr rfl))) (amplitude p e M.q₁.val) M.q₁.property

def delta : Additive (GKS (supQ s)) →+ Fin p := P.rightChar e - P.leftChar e

variable [Finite Γ]

theorem left_char (g : GKS (supQ s)) :
    (P.marks e).left.ψ (π g) = ZMod.finEquiv p (P.leftChar e (ofMul g)) := by
  obtain ⟨u,rfl⟩ := π_surjective s g
  rw [leftChar,Mark.etaAt_π]
  exact P.left e _ (shift_spec _ _).symm u

theorem right_char (g : GKS (supQ s)) :
    (P.marks e).right.ψ (π g) = ZMod.finEquiv p (P.rightChar e (ofMul g)) := by
  obtain ⟨u,rfl⟩ := π_surjective s g
  rw [rightChar,Mark.etaAt_π]
  exact P.right e _ (shift_spec _ _).symm u

/-- Local matching is tested on a single canonical Frobenius. -/
def matching (fix : ∀ v : s, v ∉ old → v ≠ M.q₀ → v ≠ M.q₁ →
      P.delta e (ofMul (loc point s v.val (North.frob v.val))) = 0)
    (v : s) (hv : v ∉ old) (hl : v ≠ M.q₀) (hr : v ≠ M.q₁) :
    (P.marks e).MatchAt v := by
  apply P.matchAt e v hl hr
  have h := (character_loc e s v.val (P.delta e) (North.frob v.val)).trans (fix v hv hl hr)
  rw [delta,AddMonoidHom.sub_apply,sub_eq_zero] at h
  exact (P.right_char e _).trans ((congrArg (ZMod.finEquiv p) h).trans (P.left_char e _).symm)

variable (R : Type*) [CommRing R] [Algebra (ZMod p) R]

abbrev direction :=
  ((P.marks e).pair (localSource p e M π P.lc) (RingHom.id (ZMod p))).dir R

theorem slope (g : GKS (supQ s)) :
    (P.direction e R).ψ (π g) = ((P.delta e (ofMul g)).val : R) := by
  change algebraMap (ZMod p) R ((P.marks e).right.ψ (π g) - (P.marks e).left.ψ (π g)) = _
  rw [P.left_char,P.right_char,← map_sub]
  let u := P.delta e (ofMul g)
  change algebraMap (ZMod p) R (ZMod.finEquiv p u) = (u.val : R)
  have he := map_natCast (ZMod.finEquiv p) u.val
  rw [Fin.cast_val_eq_self] at he
  rw [he,map_natCast]

end Packet
end FieldModel
end ECPoints.Global.Prime.Excision.Marked

#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.with_amplitudes
#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Packet.matching
#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Packet.slope
