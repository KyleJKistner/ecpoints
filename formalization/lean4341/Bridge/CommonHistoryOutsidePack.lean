import Bridge.CommonHistoryOutsideHeight

/-!
# Reconstructing characters from the uncharged local factors
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7900

namespace ECPoints.Conductor.HaarFinite.Outside
open ECPoints.Statement ECPoints.PowerLocal Tame
open OAI.NumberTheory.RankCircuits.XL North
open Function Filter
open scoped Classical Topology

variable {G : Type} [CommGroup G] [Fintype G] {X : ℝ}
  (p : Nat.Primes) (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

variable (f : ↥(sample p T G X))

def free : Sample G {p} X :=
  Split.ofSupport (primes p T f.val (lc p T f)) (Tame.read f.val) (by
    intro q hq
    obtain ⟨hne,h1⟩ := (Tame.active_iff p f.val (lc p T f) q).mp (Finset.mem_sdiff.mp hq).1
    rw [Tame.labels,ite_eq_right (mt Finset.mem_singleton.mp hne)]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,h1,Tame.read_tame p q hne hG f.val (lc p T f)⟩)
    (bound p T f)

theorem free_read {q : Nat.Primes} (hq : q ≠ p) (ht : q ∉ T) :
    Split.value (free p T hG f) q = Tame.read f.val q := by
  rw [free,Split.value_ofSupport]
  split
  · rfl
  · rename_i hn
    exact Eq.symm (by_contra fun h => hn
      (Finset.mem_sdiff.mpr ⟨(Tame.active_iff p _ _ q).mpr ⟨hq,h⟩,ht⟩))

def wildLabel : Choices p (Tame.level p hG) G :=
  Classical.choose (Wild.factor p (Tame.level p hG) hp (Nat.succ_pos _)
    (uniform_exp p hG) f.val (lc p T f))

theorem wild_spec (i : GLoc p) (hi : i ∈ inertia p) :
    wildLabel p T hp hG f (Wild.modPower p (Tame.level p hG) (loc p i)) = f.val (loc p i) :=
  (Classical.choose_spec (Wild.factor p (Tame.level p hG) hp (Nat.succ_pos _)
    (uniform_exp p hG) f.val (lc p T f))).1 i hi

abbrev Extras (G : Type) [CommGroup G] (n : ℕ) := Choices p n G × (↥T → G)

/-- Record the characteristic-p inertia action and one generator reading
at every other omitted prime, together with one bounded tame tuple. -/
def pack (X : ℝ) : ↥(sample p T G X) ↪
    Extras p T G (Tame.level p hG) × Sample G {p} X where
  toFun f := ((wildLabel p T hp hG f,fun q => Tame.read f.val q.val),free p T hG f)
  inj' a b h := by
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    obtain ⟨hw,ht⟩ := Prod.mk.inj h₁
    apply Subtype.ext
    apply Patching.determined _ _ (lc p T a) (lc p T b)
    intro q
    by_cases hq : q = p
    · subst q
      intro i hi
      rw [← wild_spec p T hp hG a i hi, ← wild_spec p T hp hG b i hi, hw]
    apply Tame.same_on_inertia p q hq hG (lc p T a) (lc p T b)
    by_cases hmem : q ∈ T
    · exact congrFun ht ⟨q,hmem⟩
    rw [← free_read p T hG a hq hmem, ← free_read p T hG b hq hmem,h₂]

include hp hG in
theorem finite (X : ℝ) : Finite ↥(sample p T G X) :=
  Finite.of_injective _ (pack p T hp hG X).injective

#print axioms pack
#print axioms finite

end ECPoints.Conductor.HaarFinite.Outside
