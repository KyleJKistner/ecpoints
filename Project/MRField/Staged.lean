import MRField.MarkChange

/-!
# Residual spaces with prescribed local conditions

The conditions may be chosen separately at each site. Nothing requires
a single global character inducing them all.
-/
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
variable {C : (v : Marked) → AddSubgroup (groupAt k v → M)}
  {s : Finset Marked} {v : Marked}


def loc (k : Type) [Field k] [NumberField k] (M : Type) [AddCommGroup M] (v : Marked) :
    (SAV.GK k → M) →+ (groupAt k v → M) where
  toFun z t := z t.val
  map_zero' := rfl
  map_add' _ _ := rfl

def staged (ρ : DiscreteAction (SAV.GK k) M) (B : AddSubgroup M) (P : Nat.Primes → Prop)
    (C : (v : Marked) → AddSubgroup (groupAt k v → M)) (s : Finset Marked) :
    AddSubgroup (SAV.GK k → M) where
  carrier := {z | z ∈ ρ.cycles ∧ (∀ g, z g ∈ B) ∧
    (∀ v ∈ s, loc k M v z ∈ C v) ∧
    ∀ u : Marked, P u.1 → (∀ w ∈ s, site k u ≠ site k w) →
      ∀ t ∈ quietAt k u, z t = 0}
  zero_mem' := ⟨ρ.cycles.zero_mem,fun _ => B.zero_mem,fun v _ => (C v).zero_mem,
    fun _ _ _ _ _ => rfl⟩
  add_mem' {z w} hz hw := ⟨ρ.cycles.add_mem hz.1 hw.1,
    fun g => B.add_mem (hz.2.1 g) (hw.2.1 g),
    fun v hv => (C v).add_mem (hz.2.2.1 v hv) (hw.2.2.1 v hv),
    fun u hu ha t ht => by rw [Pi.add_apply,hz.2.2.2 u hu ha t ht,
      hw.2.2.2 u hu ha t ht,zero_add]⟩
  neg_mem' {z} hz := ⟨ρ.cycles.neg_mem hz.1,
    fun g => B.neg_mem (hz.2.1 g),
    fun v hv => (C v).neg_mem (hz.2.2.1 v hv),
    fun u hu ha t ht => by rw [Pi.neg_apply,hz.2.2.2 u hu ha t ht,neg_zero]⟩

theorem staged_empty : staged ρ B P C ∅ = fixedPool ρ B P := by
  ext z
  constructor
  · intro h
    exact ⟨h.1,h.2.1,fun r hr i => h.2.2.2 ⟨r,i⟩ hr (by simp)⟩
  intro h
  exact ⟨h.1,h.2.1,by simp,fun u hu _ => h.2.2 u.1 hu u.2⟩

theorem remove_site (hu : unramified ρ B P)
    (hz : z ∈ staged ρ B P C (insert v s)) (ht : ∀ t ∈ quietAt k v, z t = 0) :
    z ∈ staged ρ B P C s := by
  refine ⟨hz.1,hz.2.1,fun u h => hz.2.2.1 _ (Finset.mem_insert_of_mem h),?_⟩
  intro w hw ha
  by_cases he : site k w = site k v
  · exact mark_zero hu hz.1 hz.2.1 hw he ht
  exact hz.2.2.2 w hw (by simpa only [Finset.forall_mem_insert] using And.intro he ha)

theorem same_zero (hu : unramified ρ B P) :
    (loc k M v).ker ⊓ staged ρ B P C (insert v s) =
      (loc k M v).ker ⊓ staged ρ B P C s := by
  ext z
  constructor
  · rintro ⟨h,hz⟩
    exact ⟨h,remove_site hu hz (fun t ht => congrFun
      (show loc k M v z = 0 from h) ⟨t,contained v.2 k ht⟩)⟩
  rintro ⟨h,hz⟩
  refine ⟨h,hz.1,hz.2.1,?_,fun u h₀ ha => hz.2.2.2 u h₀
    (fun w hw => ha _ (Finset.mem_insert_of_mem hw))⟩
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl|hw
  · rw [show loc k M w z = 0 from h]
    exact (C w).zero_mem
  exact hz.2.2.1 _ hw

end MRField.Ambient
#print axioms MRField.Ambient.same_zero
