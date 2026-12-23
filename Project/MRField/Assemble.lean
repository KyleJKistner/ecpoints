import MRField.Packets

/-!
# Inverting the product parametrization
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Ray
open Finset Place Idele
variable {K : Type} [Field K] [NumberField K] {m n : ℕ}
  {S D : Finset (FinPlace K)} {v : FinPlace K}

namespace Section
variable (s : Section S n)

def assemble (z : Hecke K × Packet n K) := z.1 * s.combine z.2

theorem assemble_pow {a : Hecke K} {x : Packet n K} (ha : a ∈ allowed S n)
    (hx : Disjoint x.1 S) : s.assemble (a,x) ^ n = 1 := by
  change (a * s.combine x) ^ n = 1
  rw [mul_pow,s.combine_pow _ hx,ha.1,one_mul]

theorem read {a : Hecke K} {x : Packet n K} (ha : a ∈ allowed S n)
    (hx : Disjoint x.1 S) (v : x.1) :
    reading v (s.assemble (a,x)) = (x.2 v).val.val := by
  have hv : v.val ∉ S := disjoint_left.mp hx v.property
  rw [assemble,map_mul,silent.mpr (mt (@ha.2 _) hv),one_mul,s.combine_at x hx]

theorem support {a : Hecke K} {x : Packet n K} (ha : a ∈ allowed S n)
    (hx : Disjoint x.1 S) : Cond.ram (s.assemble (a,x)) \ S = x.1 := by
  apply Finset.ext
  intro v
  constructor
  · intro hv
    obtain ⟨hr,hs⟩ := mem_sdiff.mp hv
    by_contra hm
    apply silent.mp _ hr
    rw [assemble,map_mul,silent.mpr (mt (@ha.2 _) hs),one_mul,s.combine_other x hx hs hm]
  intro hv
  refine mem_sdiff.mpr ⟨?_,disjoint_left.mp hx hv⟩
  by_contra hn
  exact (x.2 ⟨v,hv⟩).property (Subtype.ext ((s.read ha hx ⟨v,hv⟩).symm.trans (silent.mpr hn)))

theorem recover {a : Hecke K} {x : Packet n K} (ha : a ∈ allowed S n)
    (hx : Disjoint x.1 S) : packet S _ (s.assemble_pow ha hx) = x :=
  equal_packets _ _ (s.support ha hx) (fun v _ hv => s.read ha hx ⟨v,hv⟩)

theorem injective {F : Set (Packet n K)} (hf : ∀ x ∈ F, Disjoint x.1 S) :
    Set.InjOn s.assemble (allowed S n ×ˢ F) := by
  rintro ⟨a,x⟩ ⟨ha,hx⟩ ⟨b,y⟩ ⟨hb,hy⟩ he
  have ex := s.recover ha (x := x) (hf x hx)
  have ey := s.recover hb (x := y) (hf y hy)
  have hxy : x = y := ex.symm.trans (((packet_iff _ _).mpr (fun v _ => congrArg (reading v) he)).trans ey)
  subst y
  have e : a * s.combine x = b * s.combine x := he
  rw [mul_right_cancel e]

theorem image [NeZero n] (hd : Disjoint D S) (X : ℝ) :
    s.assemble '' (allowed S n ×ˢ (Euler.words Primes.q (Letter n) D X : Set (Packet n K))) =
      Primes.partialCount S D n X := by
  ext ψ
  constructor
  · rintro ⟨⟨a,x⟩,⟨ha,hx⟩,rfl⟩
    have hm := Euler.mem_words.mp hx
    have ht : Disjoint x.1 S := Disjoint.mono_left (Euler.mem_window.mp hm).1 hd
    exact Set.mem_iUnion₂.mpr ⟨x.1,hm,s.assemble_pow ha ht,s.support ha ht⟩
  intro h
  obtain ⟨t,ht,hψ,he⟩ := Set.mem_iUnion₂.mp h
  let x := packet S ψ hψ
  have hm : x ∈ Euler.words Primes.q (Letter n) D X := Euler.mem_words.mpr
    (show Cond.ram ψ \ S ∈ Euler.window Primes.q D X by rw [he]; exact ht)
  exact ⟨⟨ψ / s.combine x,x⟩,⟨s.remainder ψ hψ,hm⟩,div_mul_cancel _ _⟩

end Section
end Ray
end MRField
#print axioms MRField.Ray.Section.injective
#print axioms MRField.Ray.Section.image
