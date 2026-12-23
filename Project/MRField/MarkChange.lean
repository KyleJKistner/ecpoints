import MRField.ActualOptimum
import MRField.FixedPool
import OAI.NumberTheory.Transcendence.Arith.Local.PointedFrob

/-! # Changing the marking of an unramified test -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField.Ambient
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Local Filter
open scoped Classical
variable {k M : Type} [Field k] [NumberField k] [AddCommGroup M]
  {ρ : DiscreteAction (SAV.GK k) M} {B : AddSubgroup M}
  {P : Nat.Primes → Prop} {z : SAV.GK k → M}

abbrev site (k : Type) [Field k] [NumberField k] (v : Marked) : FinPlace (Arch.number k) :=
  finPlace (Arch.number k) v.2

abbrev quietAt (k : Type) [Field k] [NumberField k] (v : Marked) :=
  inertiaRegion v.2 k

def unramified (ρ : DiscreteAction (SAV.GK k) M) (B : AddSubgroup M)
    (P : Nat.Primes → Prop) : Prop :=
  ∀ v : Marked, P v.1 → ∀ t ∈ quietAt k v, ∀ x ∈ B, ρ.act t x = x

theorem conjugator (v w : Marked) (hs : site k v = site k w) :
    ∃ σ : SAV.GK k, ∀ t ∈ quietAt k v, σ*t*σ⁻¹ ∈ quietAt k w := by
  obtain ⟨σ,hσ⟩ := exists_conjFrob hs
  refine ⟨(Arch.group k).symm σ,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  refine ⟨MulAut.conj σ t,(hσ.inertia t).mp ht,?_⟩
  simp only [MulAut.conj_apply,map_mul,map_inv,MulEquiv.coe_toMonoidHom]

theorem conjugate_zero {G : Type} [Group G] [TopologicalSpace G]
    {r : DiscreteAction G M} {w : G → M} (hw : w ∈ r.cycles)
    {σ t : G} (hz : w (σ*t*σ⁻¹) = 0) (hf : r.act t (w σ⁻¹) = w σ⁻¹) : w t = 0 := by
  have he : w (1 : G) = 0 := by
    have a := hw.2 1 1
    rw [one_mul,map_one] at a
    exact add_left_cancel (show w 1 + w 1 = w 1 + 0 from a.symm.trans (add_zero _).symm)
  have h : r.act σ (w t) = 0 := by
    rw [mul_assoc,hw.2,hw.2,hf,map_add] at hz
    have a := hw.2 σ σ⁻¹
    rw [mul_inv_cancel,he] at a
    calc
      _ = w σ + (r.act σ (w t) + r.act σ (w σ⁻¹)) := by
        nth_rw 1 [← zero_add (r.act σ (w t)),a]
        abel
      _ = 0 := hz
  have hh := congrArg (r.act σ⁻¹) h
  rw [← end_mul,← map_mul,inv_mul_cancel,map_one,map_zero] at hh
  exact hh

theorem mark_zero (hu : unramified ρ B P) (hz : z ∈ ρ.cycles) (hb : ∀ g, z g ∈ B)
    {v w : Marked} (hv : P v.1) (he : site k v = site k w)
    (h : ∀ t ∈ quietAt k w, z t = 0) : ∀ t ∈ quietAt k v, z t = 0 := by
  obtain ⟨σ,hσ⟩ := conjugator v w he
  intro t ht
  exact conjugate_zero hz (h _ (hσ _ ht)) (hu v hv t ht _ (hb _))

end MRField.Ambient
#print axioms MRField.Ambient.mark_zero
