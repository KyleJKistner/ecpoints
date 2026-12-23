import MRField.TrialProjection
import MRField.LiftChoice

/-!
# Projecting between histories with different old primes

The exceptional rational primes may depend on the old choices. On
the tested interval a pointing at a degree-one prime forces the
same exclusions for every admissible history.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical


namespace Auxiliary
open Local Place Finset IntermediateField Frobenius
variable {K M L : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [NumberField L]
  {n : ℕ} [NeZero n] {F : Finset Kˣ} {r : Nat.Primes}

variable {ζ : L} {S : Finset (FinPlace K)} {u : Set Nat.Primes}
open Ray

open Primes Prime.PIT
variable {h : K ≤ L} {v : FinPlace K}

open Primes.Cells Sites Euler Ray Symbols
variable {A : Type} (s : Setup h n) {c : Atom K n → A}
  {U X a b : ℝ} {i j J : ℕ} {I : Type} [Fintype I]
  {t : I → FinPlace K} {α : I → Kˣ}

variable {s} {G : Type} [Group G] [Fintype G] {N : ℕ} [NeZero N]
  {R : Finset Nat.Primes} {C : ℝ} {ρ : GK L →* G}

variable {I' : Type} [Fintype I'] {t' : I' → FinPlace K} {R' : Finset Nat.Primes}
  {D : Type} [Group D] [Fintype D] {m : ℕ} [NeZero m]


omit [Fintype G] [Group G] [NeZero N] in
theorem Shield.rebase_mem (d : Shield s c t R U X i j) (d' : Shield s c t' R' U X i j)
    (hn : 1 < n) (hu : 0 < U) (u : Trials L G N R U i j) :
    u.1.val ∈ Frobenius.segment R' (Real.log (endpt U i j)) (Real.log (endpt U i (j+1))) := by
  let w : Trials L G n R U i j := ⟨u.1,u.2.1,u.2.2.1,1⟩
  have he : (d.take hn hu (dvd_refl n) w).val.1.resPrime = u.1.val := by
    let _ := incAlg h
    exact (Sites.mem.mp (Sites.downstairs (K := K) u.2.1.prop)).1
  have h₁ := d'.untouched (d.take hn hu (dvd_refl n) w)
  rw [he] at h₁
  have h₂ := mem_segment.mp u.1.prop
  exact mem_segment.mpr ⟨h₂.1,h₂.2.1,h₁⟩

def Shield.rebase (d : Shield s c t R U X i j) (d' : Shield s c t' R' U X i j)
    (hn : 1 < n) (hu : 0 < U) : Trials L G N R U i j ≃ Trials L G N R' U i j where
  toFun u := ⟨⟨u.1.val,d.rebase_mem d' hn hu u⟩,u.2⟩
  invFun u := ⟨⟨u.1.val,d'.rebase_mem d hn hu u⟩,u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Shield.project (d : Shield s c t R U X i j) (d' : Shield s c t' R' U X i j)
    (hn : 1 < n) (hu : 0 < U) (proj : G →* D) (hd : m ∣ N) :
    Trials L G N R U i j → Trials L D m R' U i j :=
  d.rebase d' hn hu ∘ shorten proj hd

theorem Shield.project_mass (d : Shield s c t R U X i j) (d' : Shield s c t' R' U X i j)
    (hn : 1 < n) (hu : 0 < U) (proj : G →* D) (hs : Function.Surjective proj) (hd : m ∣ N) :
    EqualMass (d.project d' hn hu proj hd) (ratio G D N m) :=
  (shorten_mass proj hs hd).equiv (d.rebase d' hn hu)

omit [Fintype G] [Fintype D] in
theorem Shield.project_read (d : Shield s c t R U X i j) (d' : Shield s c t' R' U X i j)
    (hn : 1 < n) (hu : 0 < U) (proj : G →* D) (hd : m ∣ N) (he : ∀ y : D, y^m = 1)
    (u : Trials L G N R U i j) :
    proj (traceOf ρ d.avoid u) = traceOf (proj.comp ρ) d'.avoid (d.project d' hn hu proj hd u) :=
  shorten_read proj hd he d.avoid u

omit [Fintype G] [Fintype D] [NeZero N] [NeZero m] in
theorem Shield.project_mark (d : Shield s c t R U X i j) (d' : Shield s c t' R' U X i j)
    (hn : 1 < n) (hu : 0 < U) (proj : G →* D) (hd : m ∣ N) (he : n ∣ m)
    (u : Trials L G N R U i j) :
    d'.take hn hu he (d.project d' hn hu proj hd u) = d.take hn hu (he.trans hd) u := by
  have aux : ZMod.unitsMap he (ZMod.unitsMap hd u.2.2.2) =
      ZMod.unitsMap (he.trans hd) u.2.2.2 :=
    congrArg (fun l : (ZMod N)ˣ →* (ZMod n)ˣ => l u.2.2.2) (ZMod.unitsMap_comp he hd)
  apply Subtype.ext
  let _ := incAlg h
  have := s.gal
  have := galoisRel h
  change atom (markOf s.primitive hn (dvd_refl n) he d'.safe (d.project d' hn hu proj hd u)) =
    atom (markOf s.primitive hn (dvd_refl n) (he.trans hd) d.safe u)
  unfold markOf
  dsimp only [project,Function.comp_apply,rebase,Equiv.coe_fn_mk,shorten]
  rw [aux]
  rfl

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.Shield.project_mass
#print axioms MRField.Auxiliary.Shield.project_mark
