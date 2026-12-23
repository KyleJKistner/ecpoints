import MRField.PointedSlot

/-!
# Compatibility of conjugators and generator choices

One uniform trial at a sufficiently large finite level can be used to
sample all its quotients. This is an exact identity, independent of
the analytic estimates.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sites
open Local Prime.PIT Place Primes Finset Ray
variable {K : Type} [Field K] [NumberField K]
  {L : IntermediateField ℚ ℂ} [NumberField L] [Algebra K L] [IsGalois K L]
  {v : FinPlace K} {r : Nat.Primes} {w : FinPlace L}

open Symbols Frobenius CyclicTests Real
open OAI.NumberTheory.RankCircuits.PNT
variable {I : Type} [Fintype I] {m n : ℕ} [NeZero m] [NeZero n]
  {ζ : L} {S : Finset (FinPlace K)} {t : I → FinPlace K} {α : I → Kˣ}
  {R : Finset Nat.Primes} {u z Y δ : ℝ}

open Primes.Cells Euler
variable {G : Type} [Group G] [Fintype G] {N : ℕ} [NeZero N]
  {H W U : ℝ} {i j J : ℕ} {q : GK L →* G}
  {A : Type} {c : Atom K m → A} {b : A}


variable {D : Type} [Group D] [Fintype D]

def shorten (proj : G →* D) (hd : n ∣ N) (s : Trial L G N R u z) :
    Trial L D n R u z :=
  ⟨s.1,s.2.1,proj s.2.2.1,ZMod.unitsMap hd s.2.2.2⟩

def ratio (G D : Type) [Fintype G] [Fintype D]
    (N n : ℕ) [NeZero N] [NeZero n] : ℝ :=
  (Fintype.card G : ℝ) / Fintype.card D *
    ((Fintype.card (ZMod N)ˣ : ℝ) / Fintype.card (ZMod n)ˣ)

theorem shorten_mass (proj : G →* D) (hs : Function.Surjective proj) (hd : n ∣ N) :
    EqualMass (shorten (L := L) (R := R) (u := u) (z := z) proj hd) (ratio G D N n) := by
  constructor
  · unfold ratio
    positivity
  intro f
  rw [Fintype.sum_sigma,Fintype.sum_sigma,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp_rw [Fintype.sum_prod_type]
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have he (g : G) :
      (∑ a : (ZMod N)ˣ, f (shorten proj hd ⟨r,w,g,a⟩)) =
      (Fintype.card (ZMod N)ˣ : ℝ) / Fintype.card (ZMod n)ˣ *
        ∑ b : (ZMod n)ˣ, f ⟨r,w,proj g,b⟩ :=
    uniform_sum _ (ZMod.unitsMap_surjective hd) (fun b => f ⟨r,w,proj g,b⟩)
  simp_rw [he]
  rw [← mul_sum,uniform_sum proj hs (fun y => ∑ b, f ⟨r,w,y,b⟩),ratio]
  ring

omit [Fintype G] [Fintype D] in
theorem shorten_read (proj : G →* D) (hd : n ∣ N) (he : ∀ y : D, y^n = 1)
    (a : Avoid L R) (s : Trial L G N R u z) :
    proj (traceOf q a s) = traceOf (proj.comp q) a (shorten proj hd s) :=
  rotate_read_map proj hd he q _ _ _ _

omit [Fintype G] [Fintype D] [NeZero N] [NeZero m] [NeZero n] in
theorem shorten_twice {D' : Type} [Group D'] (proj : G →* D) (π' : D →* D')
    (hd : n ∣ N) (hd' : m ∣ n) (s : Trial L G N R u z) :
    shorten π' hd' (shorten proj hd s) = shorten (π'.comp proj) (hd'.trans hd) s := by
  have aux := congrArg (fun l : (ZMod N)ˣ →* (ZMod m)ˣ => l s.2.2.2) (ZMod.unitsMap_comp hd' hd)
  simp only [MonoidHom.comp_apply] at aux
  simp only [shorten,aux,MonoidHom.comp_apply]

end Sites
end MRField
#print axioms MRField.Sites.shorten_mass
