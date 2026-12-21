import PrimePowerSwitch

/-!
# Full precision matching and the residual marked character

The marking order, the projected order, and the residue characteristic
need not coincide. This file keeps their reductions and the scalar
source in the simultaneous matrix compatible.
-/

set_option autoImplicit false
open scoped Fin.CommRing
noncomputable section
namespace ECPoints.PrimePowerSwitch

open Selmer Selmer.SwitchRing Frame.Arithmetic Additive

section Matching

variable {d p a h N M : ℕ} [NeZero d] [NeZero N] [NeZero M] [NeZero p]

def reduceExponent (dvd : d ∣ N) : Fin N →+* Fin d where
  toFun i := ⟨i.val%d, Nat.mod_lt _ (NeZero.pos d)⟩
  map_zero' := Fin.ext (by simp)
  map_one' := Fin.ext (by simp [Fin.val_one',Nat.mod_mod_of_dvd _ dvd])
  map_add' x y := Fin.ext (by
    exact (Nat.mod_mod_of_dvd (x.val + y.val) dvd).trans (Nat.add_mod _ _ _))
  map_mul' x y := Fin.ext (by
    exact (Nat.mod_mod_of_dvd (x.val * y.val) dvd).trans (Nat.mul_mod _ _ _))

theorem reduce_twice (d₁ : d ∣ N) (d₂ : N ∣ M) (i : Fin M) :
    reduceExponent d₁ (reduceExponent d₂ i) = reduceExponent (d₁.trans d₂) i :=
  Fin.ext (Nat.mod_mod_of_dvd _ d₁)

variable (hN : N = p^(a+1)) (hM : M = p^(h+1)) (le : a ≤ h)

include hN hM le in
omit [NeZero p] [NeZero N] [NeZero M] in
theorem projected_order : N ∣ M := by
  rw [hN,hM]
  exact pow_dvd_pow _ (Nat.succ_le_succ le)

theorem projected_digit (i : Fin M) :
    lowerExponent hN (reduceExponent (projected_order hN hM le) i) = lowerExponent hM i :=
  Fin.ext (Nat.mod_mod_of_dvd _ (order_dvd hN))

theorem projected_label {K : Type*} [CommRing K] {ζ : K} (root : ζ ^ M = 1)
    (i : Fin M) (x : K) (q : ℕ) (divisibility : M ∣ q - 1)
    (label : ζ ^ i.val = x ^ ((q - 1) / M)) :
    (ζ ^ (p^h)) ^ (lowerExponent hN (reduceExponent (projected_order hN hM le) i)).val =
      x ^ ((q - 1) / p) := by
  rw [projected_digit hN hM le]
  exact residue_label hM root i x q divisibility label

variable {Γ ι : Type*} [Group Γ]
  (left right : ι → Additive Γ →+ Fin M)

def directions (dvd : N ∣ M) : ι → Additive Γ →+ Fin N :=
  fun i => (reduceExponent dvd).toAddMonoidHom.comp (right i - left i)

omit [NeZero p] in
theorem locally_unchanged (dvd : N ∣ M) (g : Γ)
    (matching : ∀ i, reduceExponent dvd (left i (ofMul g)) =
      reduceExponent dvd (right i (ofMul g))) :
    ν (directions left right dvd) g = 1 := by
  apply (unchanged _ _).mpr
  intro i
  change reduceExponent dvd (right i (ofMul g) - left i (ofMul g)) = 0
  rw [map_sub,matching,sub_self]

theorem marked_difference (i : ι) (g : Γ) :
    lowerExponent hN (directions left right (projected_order hN hM le) i (ofMul g)) =
      lowerExponent hM (right i (ofMul g)) - lowerExponent hM (left i (ofMul g)) := by
  change lowerExponent hN (reduceExponent (projected_order hN hM le) (right i (ofMul g) - left i (ofMul g))) = _
  rw [projected_digit hN hM le,map_sub]

end Matching

section ScalarSource

variable {J k : Type} [CommRing J] [StarRing J] [Field k] {p a N : ℕ} (C : Cyclo.Data J k N)

include C in
theorem cyclotomic_domain : IsDomain J := by
  have nt : (0 : J) ≠ 1 := fun h => zero_ne_one ((map_zero C.ρ).symm.trans
    ((congrArg C.ρ h).trans (map_one C.ρ)))
  letI : Nontrivial J := ⟨0,1,nt⟩
  letI : NoZeroDivisors J := ⟨by
    intro x y he
    by_contra! hn
    obtain ⟨m,u,rfl⟩ := C.uniformizer.factor x hn.1
    obtain ⟨n,v,rfl⟩ := C.uniformizer.factor y hn.2
    rw [mul_mul_mul_comm, ← pow_add] at he
    exact C.nonzero _ ((u.isUnit.mul v.isUnit).mul_left_eq_zero.mp he)⟩
  exact NoZeroDivisors.to_isDomain _

variable [IsDomain J] (hp : Irreducible p) (hN : N = p^(a+1))
    (primitive : IsPrimitiveRoot C.u N)

theorem traceScalar_full (r : ℕ) :
    traceScalar C hp hN primitive (show N.totient*r ≤ N.totient*r from le_rfl) =
      scalarAt C hp hN primitive r := by
  apply RingHom.ext
  intro x
  obtain ⟨y,hy⟩ := C.onto _ (scalarAt C hp hN primitive r x)
  rw [traceScalar,RingHom.comp_apply, ← hy,C.down_apply]

theorem traceMap_full [NeZero N] (r : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    traceMap C hp hN primitive (show N.totient*r ≤ N.totient*r from le_rfl) ι =
      (SwitchRing.scalar (Switches ι N)).comp (scalarAt C hp hN primitive r) := by
  rw [traceMap,traceScalar_full]

end ScalarSource
end ECPoints.PrimePowerSwitch
