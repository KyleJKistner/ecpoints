import Bridge.HaarFiniteDifference

/-!
# Detecting characters by mixed coefficients in the final visible layer

The available mixed terms only need to generate each successive additive
quotient. A character selects the last layer on which it is nontrivial,
then detects one generator in that layer. The criterion itself makes no
reference to characters.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

namespace ECPoints.Conductor.HaarFinite

open Selmer.Difference
open scoped Classical

variable {T : Type*} [AddCommGroup T] {R : Type*} [CommRing R] {D X : Type*}
    {j l m : ℕ}

/-- Subgroup of matrices divisible entrywise by the indicated power. -/
def layer (π : R) (ι : T →+ Matrix D D R) (j : ℕ) : AddSubgroup T where
  carrier := {v | InLayer π ι j v}
  zero_mem' := by
    intro r s
    rw [map_zero, Matrix.zero_apply]
    exact dvd_zero _
  add_mem' := by
    intro v w hv hw r s
    rw [map_add, Matrix.add_apply]
    exact dvd_add (hv r s) (hw r s)
  neg_mem' := by
    intro v hv r s
    rw [map_neg, Matrix.neg_apply]
    exact dvd_neg.mpr (hv r s)

theorem layer_antitone (π : R) (ι : T →+ Matrix D D R) :
    Antitone (layer π ι) :=
  fun _ _ h _ hv r s => (pow_dvd_pow π h).trans (hv r s)

theorem layer_terminal {π : R} {ι : T →+ Matrix D D R}
    (hinj : Function.Injective ι) (hπ : π ^ m = 0) : layer π ι m = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  change x = 0
  apply hinj
  ext r s
  have h := hx r s
  rw [hπ, zero_dvd_iff] at h
  rw [h, map_zero, Matrix.zero_apply]

/-- The additive subgroup on which a character is trivial. -/
def killed (ψ : AddChar T ℂ) : AddSubgroup T where
  carrier := {x | ψ x = 1}
  zero_mem' := ψ.map_zero_eq_one
  add_mem' := fun {x y} hx hy => by
    change ψ x = 1 at hx
    change ψ y = 1 at hy
    change ψ (x + y) = 1
    rw [AddChar.map_add_eq_mul, hx, hy, one_mul]
  neg_mem' := fun {x} hx => by
    change ψ x = 1 at hx
    change ψ (-x) = 1
    rw [AddChar.map_neg_eq_inv, hx, inv_one]

/-- The first invisible layer has index j+1 with 1 ≤ j < m.
This also rules out nontrivial characters at precision zero or one. -/
theorem last_visible {π : R} {ι : T →+ Matrix D D R}
    (hfirst : ∀ x, InLayer π ι 1 x) (hlast : layer π ι m = ⊥)
    (ψ : AddChar T ℂ) (hψ : ψ ≠ 0) :
    ∃ j, 1 ≤ j ∧ j < m ∧ ¬layer π ι j ≤ killed ψ ∧ layer π ι (j + 1) ≤ killed ψ := by
  have h : ∃ i, layer π ι i ≤ killed ψ := ⟨m, hlast.le.trans bot_le⟩
  have hmin := Nat.find_spec h
  have hlow : 1 < Nat.find h := by
    by_contra! he
    apply hψ
    exact AddChar.eq_zero_iff.mpr fun x => hmin (layer_antitone π ι he (hfirst x))
  have hhigh := Nat.find_min' h (show layer π ι m ≤ killed ψ from hlast.le.trans bot_le)
  refine ⟨Nat.find h - 1, by omega, by omega, Nat.find_min h (by omega), ?_⟩
  rwa [Nat.sub_add_cancel hlow.le]

/-- One mixed term available from a group-basis expansion of the same matrix
code. Its outside bits and active array together parametrize all switches. -/
def MixedArray (π : R) (ι : T →+ Matrix D D R) (j l : ℕ) (code : X → T) (v : T) :
    Prop :=
  ∃ (B : Matrix D D R), ι v = π ^ j • B ∧
    ∃ (A O : Type) (_ : Fintype A) (_ : Fintype O)
      (C : A → Matrix D D R) (n : A → Fin j → Fin l → ℕ) (outside : A → O → ℕ)
      (e : (O → Bool) × BitRows j l ≃ X),
      Mixed π C n B ∧ ∀ d x, ι (code (e (d, x))) = evaluated π C n outside d x

/-- At each positive order below the precision the available mixed terms
generate the quotient by the next layer. -/
def SpansLayers (π : R) (ι : T →+ Matrix D D R) (m l : ℕ) (code : X → T) : Prop :=
  ∀ j, 1 ≤ j → j < m → layer π ι j ≤ layer π ι (j + 1) ⊔
    AddSubgroup.closure {v | MixedArray π ι j l code v}

theorem SpansLayers.of_all {π : R} {ι : T →+ Matrix D D R} {code : X → T}
    (h : ∀ j, 1 ≤ j → j < m → ∀ v, InLayer π ι j v →
      ¬InLayer π ι (j + 1) v → MixedArray π ι j l code v) :
    SpansLayers π ι m l code := by
  intro j hj hjm v hv
  by_cases hn : InLayer π ι (j + 1) v
  · exact AddSubgroup.mem_sup_left hn
  · exact AddSubgroup.mem_sup_right (AddSubgroup.subset_closure (h j hj hjm v hv hn))

/-- Select one actual mixed generator detected by the given character. -/
theorem SpansLayers.exists_detected {π : R} {ι : T →+ Matrix D D R} {code : X → T}
    (h : SpansLayers π ι m l code) (hfirst : ∀ x, InLayer π ι 1 x)
    (hlast : layer π ι m = ⊥) (ψ : AddChar T ℂ) (hψ : ψ ≠ 0) :
    ∃ j, 1 ≤ j ∧ j < m ∧ layer π ι (j + 1) ≤ killed ψ ∧
      ∃ v, ψ v ≠ 1 ∧ MixedArray π ι j l code v := by
  obtain ⟨j, hj, hjm, hne, hk⟩ := last_visible hfirst hlast ψ hψ
  refine ⟨j, hj, hjm, hk, ?_⟩
  by_contra hnone
  apply hne
  refine (h j hj hjm).trans (sup_le hk ((AddSubgroup.closure_le _).mpr ?_))
  intro v hv
  exact by_contra fun hn => hnone ⟨v, hn, hv⟩

/-- The entire character-array input follows from mixed-coefficient
generation and the two endpoint layers. -/
theorem SpansLayers.hasArray {π : R} {ι : T →+ Matrix D D R} {code : X → T}
    (h : SpansLayers π ι m l code) (hfirst : ∀ x, InLayer π ι 1 x)
    (hlast : layer π ι m = ⊥) (ψ : AddChar T ℂ) (hψ : ψ ≠ 0) :
    HasArray m l ψ code := by
  obtain ⟨j, hj, hjm, hk, v, hv, B, hB, A, O, _, _, C, n, outside, e, hm, he⟩ :=
    h.exists_detected hfirst hlast ψ hψ
  refine ⟨j, Finset.mem_Icc.mpr ⟨hj, hjm.le⟩, v, hv,
    O → Bool, inferInstance, inferInstance, e, fun d => ?_⟩
  exact columnIdentity_of_mixed ι π v B hB C n outside d hm _ (he d) ψ (fun _ hx => hk hx)

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.layer_terminal
#print axioms ECPoints.Conductor.HaarFinite.last_visible
#print axioms ECPoints.Conductor.HaarFinite.SpansLayers.exists_detected
#print axioms ECPoints.Conductor.HaarFinite.SpansLayers.hasArray
