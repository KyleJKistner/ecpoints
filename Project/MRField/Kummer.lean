import MRField.Parameter

/-!
# Kummer classes on the trace kernel

A compatible division tower gives continuous cocycles with finite-level
coefficients. A primitive point gives exact order at every level even
after allowing boundaries from *all* torsion in the divisible group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

open DiscreteAction
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
  {ρ : DiscreteAction G M} {D : AddMonoid.End M} {p e : ℕ}

structure Division (ρ : DiscreteAction G M) (D : AddMonoid.End M) where
  y : ℕ → M
  fixed : y 0 ∈ ρ.fixed
  step : ∀ n, D (y (n+1)) = y n

namespace Division
variable (T : Division ρ D)

def base : ρ.fixed := ⟨T.y 0,T.fixed⟩

def z (n : ℕ) := ρ.boundary (T.y n)

theorem power (n : ℕ) : (D ^ n) (T.y n) = T.y 0 := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ,end_mul,T.step,ih]

theorem crossed (n : ℕ) : ρ.crossed (T.z n) := ρ.boundary_crossed _

theorem torsion (hd : ρ.stable D) (n : ℕ) (g : G) : (D ^ n) (T.z n g) = 0 := by
  rw [z,← ρ.boundary_map (hd.pow n),T.power,(ρ.fixed_iff _).mp T.fixed]
  rfl

theorem compatible (hd : ρ.stable D) (n : ℕ) (g : G) : D (T.z (n+1) g) = T.z n g := by
  rw [z,← ρ.boundary_map hd,T.step]
  rfl

def Full : Prop :=
  ∀ n b : ℕ, b < n → ∀ t, IsOfFinAddOrder t →
    (fun g => (D ^ b) (T.z n g)) ≠ ρ.boundary t

theorem full (h : Ramified ρ D p e) (hp : 0 < p)
    (hx : Primitive (restrict h.stable) T.base) : T.Full := by
  intro n b hb t ht eq
  let w := (D ^ b) (T.y n) - t
  have hw : w ∈ ρ.fixed := by
    apply (ρ.fixed_iff w).mpr
    funext g
    unfold w
    rw [ρ.boundary_sub,ρ.boundary_map (h.stable.pow b)]
    exact sub_eq_zero.mpr (congrFun eq g)
  obtain ⟨j,hj⟩ : ∃ j, n = b + (j+1) := ⟨n-b-1,by omega⟩
  let a : ρ.fixed := ⟨(D ^ j) w,fun g =>
    (DFunLike.congr_fun ((h.stable.pow j) g).eq w).trans (congrArg _ (hw g))⟩
  have hi : InfiniteOrder (T.y 0 - D ((D ^ j) w)) :=
    fun q hq he => hx a q hq (Subtype.ext he)
  have ev : (D^b) (T.y 0 - D ((D^j) w)) = (D^n) t := by
    rw [map_sub,← end_mul D (D ^ j),← pow_succ',← end_mul,← pow_add,← hj]
    rw [show w = (D ^ b) (T.y n) - t from rfl,map_sub]
    rw [← end_mul,← pow_add,add_comm n b,pow_add,end_mul,T.power,sub_sub_cancel]
  have hi' := h.preserves hi hp b
  rw [ev] at hi'
  obtain ⟨r,hr,hr'⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  exact hi' _ hr (by rw [← map_nsmul,hr',map_zero])

theorem infinite (h : Ramified ρ D p e) (hp : 0 < p) (hf : T.Full) :
    InfiniteOrder T.base := by
  intro r hr he
  have he' : r • T.y 0 = 0 := congrArg Subtype.val he
  have ht : IsOfFinAddOrder (T.y 1) := by
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    refine ⟨p^1*r,Nat.mul_pos (pow_pos hp _) hr,?_⟩
    rw [mul_smul]
    apply h.killed
    rw [map_nsmul,T.power,he']
  exact hf 1 0 one_pos _ ht (by rw [pow_zero]; rfl)

theorem not_trivial (h : Ramified ρ D p e) (hp : 0 < p)
    (hf : T.Full) (n b : ℕ) (hb : b < n) :
    ¬ρ.trivial D n (fun g => (D^b) (T.z n g)) := by
  rintro ⟨t,ht,he⟩
  exact hf n b hb t (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨_,pow_pos hp n,h.killed ht⟩) he.symm

theorem exists_iff [Module.Finite ℤ ρ.fixed] (h : Ramified ρ D p e) (hp : p.Prime)
    (hs : Function.Surjective (fun x : M => p • x)) :
    (∃ x : ρ.fixed, InfiniteOrder x) ↔ (∃ T : Division ρ D, T.Full) := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy⟩ := h.primitive hp x hx
    obtain ⟨s,hsec⟩ := (h.surj hs).hasRightInverse
    let T : Division ρ D :=
      { y := fun n => s^[n] y.val
        fixed := y.property
        step := fun n => by rw [Function.iterate_succ_apply']; exact hsec _ }
    exact ⟨T,T.full h hp.pos hy⟩
  rintro ⟨T,hT⟩
  exact ⟨_,T.infinite h hp.pos hT⟩

end Division
end MRField
#print axioms MRField.Division.exists_iff
#print axioms MRField.Division.not_trivial
