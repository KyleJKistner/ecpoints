import Selmer.KummerControlIntegral

/-!
# Lifting a geometric primitive to the inverse limit

The geometric points form an additive group carrying a single surjective
endomorphism φ and a commuting group action. Only the lattice is an
R-module. A primitive at a prescribed level can be extended to compatible
division points. The differences of their translates define an integral
continuous cocycle by the inverse limit property on points.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage
open Filter Primitive Bar KummerControl

variable {G A T R : Type*} [Group G] [AddCommGroup A] [CommRing R]
  [AddCommGroup T] [Module R T]

def delta (M : G →* AddMonoid.End A) (y : A) (g : G) : A := M g y - y

def Principal (M : G →* AddMonoid.End A) (c : G → A) : Prop := ∃ y, delta M y = c

/-- The inverse limit of the kernels of φ^n on geometric points.
Completeness refers only to compatible points, independently of G. -/
structure Tower (π : R) (L : G →* Module.End R T) (N : G → Filter G)
    (M : G →* AddMonoid.End A) where
  φ : AddMonoid.End A
  surj : Function.Surjective φ
  commute : ∀ g a, φ (M g a) = M g (φ a)
  orbit : ∀ a, LC₁ N (fun g => M g a)
  t : ℕ → T →+ A
  act : ∀ n g x, t n (L g x) = M g (t n x)
  step : ∀ n x, φ (t (n+1) x) = t n x
  kernel : ∀ n x, t n x = 0 ↔ ∃ z, x = π ^ n • z
  separate : ∀ x, (∀ n, t n x = 0) → x = 0
  complete : ∀ b : ℕ → A, (∀ n, (φ ^ n) (b n) = 0) →
    (∀ n, φ (b (n+1)) = b n) → ∃ x, ∀ n, t n x = b n

namespace Tower
variable {π : R} {L : G →* Module.End R T} {N : G → Filter G}
  {M : G →* AddMonoid.End A} (W : Tower π L N M)

/-- Above m choose successive divisions. Each increment of m prepends
one multiplication by φ to the sequence. -/
theorem divisions (m : ℕ) (y : A) :
    ∃ a : ℕ → A, a m = y ∧ ∀ n, W.φ (a (n+1)) = a n := by
  induction m with
  | zero =>
    choose s hs using W.surj
    refine ⟨fun n => (s^[n]) y,rfl,fun n => ?_⟩
    change W.φ ((s^[n.succ]) y) = (s^[n]) y
    rw [Function.iterate_succ_apply',hs]
  | succ m ih =>
    obtain ⟨a,ha,h⟩ := ih
    let b : ℕ → A
      | 0 => W.φ (a 0)
      | n+1 => a n
    refine ⟨b,ha,?_⟩
    rintro (_|n)
    · rfl
    · exact h n

theorem down (b : ℕ → A) (step : ∀ n, W.φ (b (n+1)) = b n) (n : ℕ) :
    (W.φ ^ n) (b n) = b 0 := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ]
    change (W.φ ^ n) (W.φ (b (n+1))) = _
    rw [step,ih]

theorem killed (m : ℕ) (x : T) : (W.φ ^ m) (W.t m x) = 0 := by
  have h := W.down (fun n => W.t n x) (fun n => W.step n x) m
  exact h.trans ((W.kernel 0 x).mpr ⟨x,by simp⟩)

/-- The integral continuity test can be checked one coordinate at a time. -/
theorem adic_of_coordinates (z : G → T) (a : ℕ → A)
    (hz : ∀ g n, W.t n (z g) = delta M (a n) g) : z ∈ adic π N := by
  intro g n
  apply (W.orbit (a n) g).mono
  intro h e
  change M h (a n) = M g (a n) at e
  apply (W.kernel n _).mp
  rw [map_sub,hz,hz,delta,delta,e,sub_self]

theorem closed_of_coordinates (z : G → T) (a : ℕ → A)
    (hz : ∀ g n, W.t n (z g) = delta M (a n) g) : d1 L z = 0 := by
  funext g h
  apply W.separate
  intro n
  simp only [d1,map_add,map_sub,W.act,hz,delta,map_mul]
  change M g (M h (a n)) - M g (a n) - (M g (M h (a n)) - a n) +
    (M g (a n) - a n) = 0
  abel

/-- If the differences of the translates of y are killed by φ^m, lift
them to one integral cocycle principal in geometric points at every level.
The prescribed geometric primitive y itself occurs at level m. -/
theorem lift (m : ℕ) (y : A) (hy : ∀ g, (W.φ ^ m) (delta M y g) = 0) :
    ∃ z : Z π L N, W.t m ∘ z.val = delta M y ∧
      ∀ n, Principal M (W.t n ∘ z.val) := by
  obtain ⟨a,ha,da⟩ := W.divisions m y
  let b := fun (g : G) (n : ℕ) => delta M (a n) g
  have step (g : G) (n : ℕ) : W.φ (b g (n+1)) = b g n := by
    simp only [b,delta,map_sub,W.commute,da]
  have zero (g : G) : b g 0 = 0 := by
    rw [← W.down (b g) (step g) m]
    simpa only [b,ha] using hy g
  have torsion (g : G) (n : ℕ) : (W.φ ^ n) (b g n) = 0 :=
    (W.down (b g) (step g) n).trans (zero g)
  choose z hz using fun g => W.complete (b g) (torsion g) (step g)
  refine ⟨⟨z,W.adic_of_coordinates z a hz,W.closed_of_coordinates z a hz⟩,?_,?_⟩
  · change W.t m ∘ z = delta M y
    rw [← ha]
    exact funext fun g => hz g m
  · exact fun n => ⟨a n,funext fun g => (hz g n).symm⟩

end Tower
end Selmer.KummerPreimage

#print axioms Selmer.KummerPreimage.Tower.divisions
#print axioms Selmer.KummerPreimage.Tower.killed
#print axioms Selmer.KummerPreimage.Tower.adic_of_coordinates
#print axioms Selmer.KummerPreimage.Tower.closed_of_coordinates
#print axioms Selmer.KummerPreimage.Tower.lift
