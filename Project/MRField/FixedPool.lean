import MRField.PoolExtension

/-! # Finiteness for arbitrary marked restrictions with a fixed exceptional set -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace MRField.Ambient
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Local Filter
open scoped Classical
variable {k M : Type} [Field k] [NumberField k] [AddCommGroup M]
  {L : IntermediateField ℚ ℂ} [NumberField L] (h : Arch.number k ≤ L)
  (ρ : DiscreteAction (SAV.GK k) M) (B : AddSubgroup M)

variable (P : Nat.Primes → Prop)

def fixedPool : AddSubgroup (SAV.GK k → M) where
  carrier := {z | z ∈ ρ.cycles ∧ (∀ g, z g ∈ B) ∧
    ∀ r : Nat.Primes, P r → ∀ ι : qbar →+* Qpbar r.val,
      ∀ t ∈ inertiaRegion ι k, z t = 0}
  zero_mem' := ⟨ρ.cycles.zero_mem,fun _ => B.zero_mem,fun _ _ _ _ _ => rfl⟩
  add_mem' {z w} hz hw := ⟨ρ.cycles.add_mem hz.1 hw.1,
    fun g => B.add_mem (hz.2.1 g) (hw.2.1 g),
    fun r hr i t ht => by rw [Pi.add_apply,hz.2.2 r hr i t ht,hw.2.2 r hr i t ht,zero_add]⟩
  neg_mem' {z} hz := ⟨ρ.cycles.neg_mem hz.1,
    fun g => B.neg_mem (hz.2.1 g),
    fun r hr i t ht => by rw [Pi.neg_apply,hz.2.2 r hr i t ht,neg_zero]⟩

theorem excluded_places (E : IntermediateField ℚ ℂ) [NumberField E]
    (hP : ∀ᶠ r in cofinite, P r) :
    ∃ s : Finset (FinPlace E), ∀ v ∉ s, P v.resPrime := by
  have h : Tendsto (fun v : FinPlace E => v.resPrime) cofinite cofinite :=
    fun _ hs => Set.Finite.preimage' hs fun p _ =>
      (FinPlace.finite_resPrime E p.val).subset fun _ he => congrArg Subtype.val he
  have b := eventually_cofinite.mp (h.eventually hP)
  exact ⟨b.toFinset,fun v hv => Classical.byContradiction fun hn => hv (b.mem_toFinset.mpr hn)⟩

theorem finite_fixed [Finite B] (hP : ∀ᶠ r in cofinite, P r) :
    Finite (fixedPool ρ B P) := by
  obtain ⟨E,hE,e,hs⟩ := split_exists ρ B
  obtain ⟨s,hw⟩ := excluded_places P E hP
  have := hs.finite s
  have hh : fixedPool ρ B P ≤ Ray.pool ρ B (embedGal e) s := by
    intro z hz
    exact ⟨hz.1,hz.2.1,fun v hv g hg =>
      hz.2.2 v.resPrime (hw v hv) (pointAt v) _ (inertia_embeds e v hg)⟩
  exact Finite.of_injective (Set.inclusion hh) (Set.inclusion_injective _)

end MRField.Ambient
#print axioms MRField.Ambient.finite_fixed
