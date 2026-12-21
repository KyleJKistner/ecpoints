import Bridge.PowerLocalBoxSilent
import Bridge.ConductorConditionalRestriction

/-!
# Uniform conditional law at the first silent site

The population before conditioning on width consists of every marked
prime of inertia C in the selected interval. Restricting it to width zero
is equivalent to the original sample fiber with all other choices fixed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6900
namespace ECPoints.PowerLocal.Box.Silent
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame Conditioning
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {Y X : ℝ}
  {x : Sample G S Y} {w : Nat.Primes → ℕ} {C : Subgroup G} (A : Silent X x w C)

abbrev Eligible :=
  ↥(intervalPairs G S X A.first.val (fun _ g => Subgroup.zpowers g = C))

def WidthZero (z : A.Eligible) : Prop := w z.val.1 = 0

def pairEquiv : ↥(A.box.pairs A.first) ≃ Subtype A.WidthZero where
  toFun z :=
    let h := A.pairs_iff.mp z.property
    ⟨⟨z.val, mem_intervalPairs.mpr ⟨h.1, h.2.1, h.2.2.2⟩⟩, h.2.2.1⟩
  invFun z :=
    let h := mem_intervalPairs.mp z.val.property
    ⟨z.val.val, A.pairs_iff.mpr ⟨h.1, h.2.1, z.property, h.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def equiv : A.Fiber ≃ Subtype A.WidthZero :=
  (A.box.singleEquiv A.base A.first).symm.trans A.pairEquiv

def pair (y : A.Fiber) : Nat.Primes × G := (A.equiv y).val.val

theorem pair_eq (y : A.Fiber) {q : Nat.Primes} (hq : q ∈ Split.support y.val)
    (hr : interval X A.first.val q) :
    A.pair y = (q, Split.value y.val q) :=
  A.box.atSite_eq A.base A.first y hq hr

theorem pair_spec (y : A.Fiber) :
    (A.pair y).1 ∈ Split.support y.val ∧ interval X A.first.val (A.pair y).1 ∧
      Split.value y.val (A.pair y).1 = (A.pair y).2 ∧ w (A.pair y).1 = 0 ∧
      Subgroup.zpowers (A.pair y).2 = C := by
  have h := A.box.chosen_spec (A.box.paired A.base A.first y) A.first
  have ht := A.pairs_iff.mp (A.box.atSite A.base A.first y).property
  exact ⟨h.1, h.2, rfl, ht.2.2⟩

theorem projected_full {H : Type*} [Group H] (ℓ : G →* H)
    (hfull : C.map ℓ = ⊤) (y : A.Fiber) :
    Subgroup.zpowers (ℓ (A.pair y).2) = ⊤ := by
  rw [← MonoidHom.map_zpowers, (A.pair_spec y).2.2.2.2, hfull]

theorem fixed_pos : 0 < prob (A.box.Fixed A.base A.first) := by
  have : Nonempty (Sample G S Y) := ⟨x⟩
  have : Nonempty A.Fiber := ⟨x, A.self_fixed⟩
  exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)

theorem uniform (P : A.Eligible → Prop) :
    prob (fun y : A.Fiber => P (A.equiv y).val) =
      prob (fun z : Subtype A.WidthZero => P z.val) :=
  prob_equiv A.equiv (fun z => P z.val)

theorem uniform_pair (P : Nat.Primes → G → Prop) :
    prob (fun y : A.Fiber => P (A.pair y).1 (A.pair y).2) =
      prob (fun z : ↥(A.box.pairs A.first) => P z.val.1 z.val.2) :=
  A.box.single_uniform A.base A.first (fun z => P z.val.1 z.val.2)

theorem reading_prob {ι : Type*} [Fintype ι] (f : A.Eligible → ι) (v : ι) :
    prob (fun y : A.Fiber => f (A.equiv y).val = v) =
      restrictedMass A.WidthZero f v / ∑ t, restrictedMass A.WidthZero f t := by
  rw [restrictedMass_normalize]
  exact A.uniform (fun z => f z = v)

end ECPoints.PowerLocal.Box.Silent
