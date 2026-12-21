import Bridge.PrimeWeightPower
import Selmer.MixedExcisionMarked

/-!
# Reindexing the finite local Frobenius generators

Changing the generator has no effect on inertia, localization, the
global cochain, or the correction at the old primes. The degree
generator scales inversely. The invariant of its product with the
rescaled radical is literally identical.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace ECPoints.Global.Prime.Excision.Weight
open Function Module Selmer Frobenius Boundary CochainLift Inflation OldPrimes
open Filter

variable {Γ Λ S : Type*} [Group Γ] [Group Λ] {A : Sites Γ S} {H : Sites Λ S}
  {p : ℕ} [Fact p.Prime]

structure Frame (A : Sites Γ S) (p : ℕ) [Fact p.Prime] where
  a : S → (ZMod p)ˣ
  exp : ∀ v, Power (A.fr v)
  val : ∀ v, ((exp v).n : ZMod p) = (a v).val

namespace Frame

def choose (A : Sites Γ S) [∀ v, Finite (A.D v)] (a : S → (ZMod p)ˣ) :
    Frame A p where
  a := a
  exp v := (exists_power (A.fr v) (a v)).choose
  val v := (exists_power (A.fr v) (a v)).choose_spec

variable (B : Frame A p)

abbrev sites : Sites Γ S := { A with fr := fun v => A.fr v ^ (B.exp v).n }

abbrev square (s : Square H A) : Square H B.sites where
  π := s.π
  r := s.r
  loc := s.loc

theorem frob (v : S) : B.sites.σ v = A.σ v ^ (B.exp v).n :=
  map_pow (A.loc v) (A.fr v) _

theorem generate (v : S)
    (gen : ∀ g, ∃ (n : ℕ) (a : A.D v), a ∈ A.inertia v ∧ g = A.fr v ^ n * a) :
    ∀ g, ∃ (n : ℕ) (a : B.sites.D v), a ∈ B.sites.inertia v ∧ g = B.sites.fr v ^ n * a := by
  intro g
  obtain ⟨n,b,hb,rfl⟩ := gen g
  refine ⟨(B.exp v).m * n,b,hb,?_⟩
  change _ = (A.fr v ^ (B.exp v).n) ^ _ * _
  rw [pow_mul,(B.exp v).back]

def generator {v : S} (Y : Generator A (ZMod p) v) : Generator B.sites (ZMod p) v where
  generate := B.generate v Y.generate
  y g := ((B.a v)⁻¹).val * Y.y g
  add g h := by rw [Y.add,mul_add]
  inert g h := by rw [Y.inert g h,mul_zero]
  fr := by
    have h (n : ℕ) : Y.y (A.fr v ^ n) = (n : ZMod p) := by
      induction n with
      | zero =>
        rw [pow_zero,Nat.cast_zero]
        exact Y.inert _ (A.inertia v).one_mem
      | succ n ih => rw [pow_succ,Y.add,ih,Y.fr,Nat.cast_succ]
    rw [h,B.val,Units.inv_mul]

def radical {v : S} (κ : Direction (A.D v) (ZMod p)) :
    Direction (B.sites.D v) (ZMod p) where
  ψ g := (B.a v).val * κ.ψ g
  add g h := by rw [κ.add,mul_add]

theorem normalized {v : S} (Y : Generator A (ZMod p) v)
    (κ : Direction (A.D v) (ZMod p)) (g h : A.D v) :
    (B.generator Y).y g * (B.radical κ).ψ h = Y.y g * κ.ψ h := by
  change ((B.a v)⁻¹).val * _ * ((B.a v).val * _) = _
  rw [mul_mul_mul_comm,Units.inv_mul,one_mul]

variable {R W ι : Type*} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  [AddCommGroup W] [Module R W] {f : Translation.Form R W}
  {χ : Γ →* R} {old : Finset S}

abbrev kummer (K : Kummer A χ old) : Kummer B.sites χ old where
  apart := K.apart
  τ := K.τ
  inertia := K.inertia
  detects := K.detects
  κ := K.κ
  cocycle := K.cocycle
  fixed := K.fixed
  diagonal := K.diagonal
  off := K.off

omit [Algebra (ZMod p) R] in
theorem silent [Finite W] (c : Cochain f Γ ι) (v : S) (h : c.Silent (A.σ v)) :
    c.Silent (B.sites.σ v) := by
  rw [B.frob]
  exact ((B.exp v).map (A.loc v)).silent c h

theorem value [Finite W] (c : Cochain f Γ ι) (v : S) (h : c.Silent (A.σ v)) :
    c.value (B.sites.σ v) = algebraMap (ZMod p) R (B.a v).val • c.value (A.σ v) := by
  rw [B.frob,← B.val,map_natCast]
  exact ((B.exp v).map (A.loc v)).value c h

end Frame
end ECPoints.Global.Prime.Excision.Weight
#print axioms ECPoints.Global.Prime.Excision.Weight.Frame.normalized
#print axioms ECPoints.Global.Prime.Excision.Weight.Frame.silent
#print axioms ECPoints.Global.Prime.Excision.Weight.Frame.value
