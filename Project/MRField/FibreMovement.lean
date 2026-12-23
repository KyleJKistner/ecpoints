import MRField.FibreOrbit

/-!
# Joint translations on any quotient reading the original cochains
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField.Phase
open MRChecks MRChecks.Fresh MRChecks.Directions MRChecks.Layout
open MRChecks.Translation MRChecks.Inertia MRChecks.Cochains
open scoped Classical BigOperators
variable {p k : ℕ} [Fact p.Prime] {Λ : Type}
    {G H D₀ C : Type} [Group G] [Group H] [Group D₀] [CommGroup C]
    {P : Plan p k Λ}
variable {ι : H →* G} {π : H →* D₀} {κ : D₀ →* C} {r : C} {t : Scored.Table k Λ}

structure OldReadings (P : Plan p k Λ) (ι : H →* G) (π : H →* D₀)
    (κ : D₀ →* C) (r : C) where
  F : G → Layout.Vector P
  τ : Cell P.s.pads Bool → Fin k → G
  sheets : Cell P.s.pads Bool → Cell P.s.cells Bool → Sheet G P.J (β P)
  data : ∀ a c, Old P.s F τ a c (sheets a c)
  stop : ∀ a i g, Cochains.comm (τ a i) g ∈ ι.range
  read : Slice κ r → Cell P.s.pads Bool → Cell P.s.cells Bool → ZMod p
  agrees : ∀ d y, π y = d.val → ∀ a c, read d a c = value (sheets a c) (ι y)

namespace OldReadings
variable (T : OldReadings P ι π κ r)

def span : Observation P := Submodule.span (ZMod p) (Set.range T.F)

theorem change (onto : Function.Surjective π) (u : Cell P.s.pads Bool) (g h : G) :
    ∃ b : ZMod p, b ≠ 0 ∧ b • Pi.single u (fun c => ∑ j : Directions.Part P.s.cells,
        D P (T.F g (left c j)) (T.F h (right c j))) ∈ translations T.read := by
  obtain ⟨e,he⟩ := orbit ι π onto κ r T.τ T.stop u g h
  refine ⟨-(P.s.sign : ZMod p),by simp [Split.sign],e,?_⟩
  intro d
  obtain ⟨y,z,hy,hz,hz'⟩ := he d
  funext a c
  rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul]
  rw [T.agrees _ _ hz,T.agrees _ _ hy,hz', ← sub_eq_iff_eq_add']
  rw [increment_at P.s T.F T.τ a c _ (T.data a c) (oriented P) u g h (ι y)]
  by_cases eq : u = a
  · subst a; simp
  rw [ite_eq_right eq,Pi.single_eq_of_ne (Ne.symm eq)]
  simp

theorem full (onto : Function.Surjective π)
    (joint : Joint.isolates (U P t) T.span) (det : wins P t)
    (z : Cell P.s.pads Bool → Cell P.s.cells Bool → ZMod p) :
    z ∈ translations T.read :=
  Joint.uniform (U P t) (D P) T.F left right (parts _ _) joint det T.read (T.change onto) z

end OldReadings
end MRField.Phase
#print axioms MRField.Phase.OldReadings.full
