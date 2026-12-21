import Bridge.PowerSiteFactor

/-!
# A fixed character for every redraw of the first silent interval

Strip off just the selected marked prime. The remainder is independent
of both the prime and the choice of generator. The proof compares
inertia at p, at the excluded primes and on the remaining tame part.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000

namespace ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.PowerLocal ECPoints.PowerLocal.Box
open scoped Classical Topology
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    {X : ℝ} (φ : ↥(MarkedSpace G X)) {w : Nat.Primes → ℕ} {C : Subgroup G}
    (A : Box.Silent X (reduced T (markedCoordinates p hp hG φ)) w C)

def stripped (y : A.Fiber) : GQ →* G :=
  (markFiber p T hp hG φ A y).val.val / A.selected y

theorem stripped_lc (y : A.Fiber) : IsLocallyConstant (stripped p T hp hG φ A y) :=
  (markFiber_reads p T hp hG φ A y).lc.div (A.selected_lc y)

theorem stripped_read (y : A.Fiber) (q : Nat.Primes) (ne : q ≠ p) :
    read (stripped p T hp hG φ A y) q =
      if q ∈ T then read φ.val.val q
      else if interval X A.first.val q then 1 else read φ.val.val q := by
  have hr : read (stripped p T hp hG φ A y) q =
      read (markFiber p T hp hG φ A y).val.val q / read (A.selected y) q := rfl
  rw [hr]
  by_cases ht : q ∈ T
  · have hs : read (A.selected y) q = 1 :=
      A.selected_excluded y (Finset.mem_union_right _ ht) _ (lift_mem q)
    rw [ite_eq_left ht,hs,div_one]
    have e := redrawn_excluded T (markedCoordinates p hp hG φ) y.val ht ne
    rw [realize_marked] at e
    exact e
  have outside : q ∉ ({p} ∪ T : PrimeSet) := by simp [ne,ht]
  rw [ite_eq_right ht,(markFiber_reads p T hp hG φ A y).value _ outside]
  by_cases h : interval X A.first.val q
  · rw [ite_eq_left h,A.selected_read y h,div_self']
  rw [ite_eq_right h,A.selected_off y h,div_one,A.fixed_outside y h,
    (Box.reads_marked p T hp hG φ).value _ outside]

theorem stripped_wild (y : A.Fiber) (i : GLoc p) (hi : i ∈ inertia p) :
    stripped p T hp hG φ A y (North.loc p i) = φ.val.val (North.loc p i) := by
  rw [stripped, MonoidHom.div_apply, A.selected_excluded y
    (Finset.mem_union_left T (Finset.mem_singleton_self p)) i hi,div_one]
  have e := redrawn_wild T (markedCoordinates p hp hG φ) y.val i hi
  rw [realize_marked] at e
  exact e

theorem stripped_constant (y z : A.Fiber) :
    stripped p T hp hG φ A y = stripped p T hp hG φ A z := by
  refine Patching.determined _ _ (stripped_lc p T hp hG φ A y)
    (stripped_lc p T hp hG φ A z) ?_
  intro q i hi
  by_cases e : q = p
  · subst q
    rw [stripped_wild p T hp hG φ A y i hi,stripped_wild p T hp hG φ A z i hi]
  apply same_on_inertia p q e hG (stripped_lc p T hp hG φ A y)
    (stripped_lc p T hp hG φ A z) _ i hi
  rw [stripped_read p T hp hG φ A y q e,stripped_read p T hp hG φ A z q e]

def outsideCharacter : GQ →* G := stripped p T hp hG φ A ⟨_,A.self_fixed⟩

theorem redraw (y : A.Fiber) :
    (markFiber p T hp hG φ A y).val.val =
      outsideCharacter p T hp hG φ A * A.piece (A.equiv y).val := by
  unfold outsideCharacter
  rw [stripped_constant p T hp hG φ A _ y,stripped,Box.Silent.selected,div_mul_cancel]

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.stripped_constant
#print axioms ECPoints.Conductor.HaarFinite.Tame.redraw
