import MRField.Release.ScoutLatMap

/-!
# The radical cost of changing both arguments

The two return maps may differ. Only the restriction of the adjoint
identity to the image of the second map is needed. For lattice changes
the condition follows just from the parameter identity.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 5500
namespace MRScout.Lattice
open MRField MRScout.Tower Function
open scoped Classical
variable {M N Z W : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup W]
  {D : AddMonoid.End M} {E : AddMonoid.End N} {F : AddMonoid.End W} {l t c r : ℕ}

variable (P : Family D Z) (L : Scale D E l) (R : Scale D E t)

def pull : Family E Z where
  onto := L.onto_param P.onto
  b r x y := P.b r (L.back x) (R.back y)
  left r x y z hx hy hz := by rw [map_add,P.left _ _ _ _ (L.upper hx) (L.upper hy) (R.upper hz)]
  right r x y z hx hy hz := by rw [map_add,P.right _ _ _ _ (L.upper hx) (R.upper hy) (R.upper hz)]
  balance r x y hx hy := by rw [L.reverse,R.reverse,P.balance _ _ _ (L.upper hx) (R.upper hy)]
  step r x y hx hy := by rw [L.reverse,P.step r _ _ (L.upper hx) (R.upper hy)]

theorem iterate (D : AddMonoid.End M) (n : ℕ) {x : M} (h : (D^r) x = 0) :
    (D^r) ((D^n) x) = 0 := by
  rw [← end_mul,← pow_add,Nat.add_comm,pow_add,end_mul,h,map_zero]

theorem exchange (n : ℕ) (x y : M) (hx : (D^r) x = 0) (hy : (D^r) y = 0) :
    P.b r ((D^n) x) y = P.b r x ((D^n) y) := by
  induction n generalizing y with
  | zero => rw [pow_zero];rfl
  | succ n ih =>
    rw [pow_succ' D n,end_mul,P.balance _ _ _ (iterate D n hx) hy,ih _ (Tower.shift hy),
      ← pow_succ' D n,pow_succ D n,end_mul]

def Fits : Prop := ∀ r x y, (D^r) x = 0 → (E^r) y = 0 →
  P.b r (L.back (L.out x)) (R.back y) = P.b r x ((D^l) (R.back y))

theorem fits (normal : ∀ x, L.back (L.out x) = (D^l) x) : Fits P L R := by
  intro r x y hx hy
  rw [normal,exchange P l _ _ hx (R.upper hy)]

theorem projected
    (adj : ∀ r x y, (D^r) x = 0 → (D^r) y = 0 →
      P.b r (L.back (L.out x)) y = P.b r x (L.back (L.out y)))
    (image : ∀ y, L.back (L.out (R.back y)) = (D^l) (R.back y)) :
    Fits P L R := by
  intro r x y hx hy
  rw [adj r _ _ hx (R.upper hy),image]

theorem symmetric
    (adj : ∀ r x y, (D^r) x = 0 → (D^r) y = 0 →
      P.b r (L.back (L.out x)) y = P.b r x (L.back (L.out y))) :
    Fits P L L :=
  projected P L L adj (fun y => by rw [L.turn,L.back_pow])

theorem radical (fit : Fits P L R) {y : N} (hy : y ∈ rad (pull P L R) r) :
    (D^l) (R.back y) ∈ rad P r := by
  obtain ⟨ky,ey⟩ := (mem _).mp hy
  refine ⟨iterate D l (R.upper ky),fun x hx => ?_⟩
  rw [← fit r x y hx ky]
  exact ey (L.out x) (L.lower hx)

theorem bound (fit : Fits P L R) (bd : Bounded P c) : Bounded (pull P L R) (c+l+t) := by
  intro r y hy
  have h : (D^c) ((D^l) (R.back y)) = 0 := bd r (radical P L R fit hy)
  change (E^(c+l+t)) y = 0
  rw [pow_add,end_mul,← R.turn,← R.out_pow,pow_add,end_mul,h,map_zero]

end MRScout.Lattice
#print axioms MRScout.Lattice.fits
#print axioms MRScout.Lattice.symmetric
#print axioms MRScout.Lattice.bound

