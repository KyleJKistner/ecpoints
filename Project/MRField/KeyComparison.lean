import MRField.CommonAction

/-!
# A common finite bound for simultaneous readings, independent of height
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 660000
namespace MRField.Isogeny
open MRField
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
  {ρ : DiscreteAction G M} {D : AddMonoid.End M}
  (hd : ρ.stable D) (n b : ℕ)

theorem keys_finite (ρ : DiscreteAction G M) (D : AddMonoid.End M) [Finite D.ker] :
    Finite (Keys ρ D n b) := by
  have := LiftGap.finite_levels D n
  have := finite_ends (operators ρ D n b)
  unfold Keys symbols
  infer_instance

theorem key_agree (hd : ρ.stable D) {g h : G}
    (e : key n b hd g = key n b hd h) {l : ℕ} (N : Kernel ρ D l)
    (hn : l+b ≤ n) {y : N.Space} (hy : y ∈ level N.parameter b) :
    N.action.act g y = N.action.act h y := by
  obtain ⟨x,hx,rfl⟩ := N.lift_level hn hy
  let z : level D n := ⟨x,hx⟩
  have sub : reading n b hd g - reading n b hd h ∈
      (post (step D n b) (operators ρ D n b) (step_mem n b)).range :=
    QuotientAddGroup.eq_iff_sub_mem.mp e
  obtain ⟨f,hf⟩ := sub
  have hv : (step D n b z).val ∈ N.C := by
    rw [← QuotientAddGroup.ker_mk' N.C]
    change N.q ((D^b) x) = 0
    rw [← N.param_power]
    exact hy
  have hfz := f.prop.2 l N _ hv
  rw [f.prop.1 z] at hfz
  have hsub : ((reading n b hd g - reading n b hd h).val z).val ∈ N.C := by
    rw [← hf]
    exact hfz
  rw [N.act,N.act]
  exact QuotientAddGroup.eq_iff_sub_mem.mpr hsub

theorem level_agree (hd : ρ.stable D) {g h : G}
    (e : (level.action n hd).act g = (level.action n hd).act h) :
    key n b hd g = key n b hd h := by
  have he : reading n b hd g = reading n b hd h := Subtype.ext e
  rw [key,key,he]

end MRField.Isogeny
#print axioms MRField.Isogeny.key_agree
