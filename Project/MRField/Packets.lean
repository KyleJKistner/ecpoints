import MRField.Extend

/-!
# A product parametrization of global characters

With the choices at S absorbed into a separate finite group, the
remaining coordinates are free local unit characters. This applies to
the whole small-prime family before imposing surjectivity.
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

abbrev Packet (n : ℕ) (K : Type) [Field K] [NumberField K] :=
  Euler.Word (Letter n (K := K))

def packet (S : Finset (FinPlace K)) (ψ : Hecke K) (h : ψ^n = 1) : Packet n K :=
  ⟨Cond.ram ψ \ S, fun v => letter v.val ψ h (mem_sdiff.mp v.property).1⟩

theorem equal_packets (x y : Packet n K) (h : x.1 = y.1)
    (hr : ∀ v, ∀ hv : v ∈ x.1, ∀ hw : v ∈ y.1,
      (x.2 ⟨v,hv⟩).val.val = (y.2 ⟨v,hw⟩).val.val) : x = y := by
  obtain ⟨s,f⟩ := x
  obtain ⟨t,g⟩ := y
  change s = t at h
  subst t
  have e : f = g := funext fun v => Subtype.ext (Subtype.ext (hr v v.property v.property))
  rw [e]

theorem packet_iff {ψ η : Hecke K} (hψ : ψ^n = 1) (hη : η^n = 1) :
    packet S ψ hψ = packet S η hη ↔ ∀ v ∉ S, reading v ψ = reading v η := by
  constructor
  · intro h v hv
    have he : Cond.ram ψ \ S = Cond.ram η \ S := congrArg Sigma.fst h
    by_cases hr : v ∈ Cond.ram ψ
    · let ev (x : Packet n K) : Char v.place.subgroup :=
        if hm : v ∈ x.fst then (x.snd ⟨v,hm⟩).val.val else 1
      have h₁ := mem_sdiff.mpr ⟨hr,hv⟩
      have h₂ : v ∈ Cond.ram η \ S := he ▸ h₁
      simpa only [ev,packet,h₁,h₂,dite_true,letter_eq] using congrArg ev h
    have ho : v ∉ Cond.ram η := fun ht =>
      hr (mem_sdiff.mp (he.symm ▸ (mem_sdiff.mpr ⟨ht,hv⟩))).1
    rw [silent.mpr hr,silent.mpr ho]
  intro h
  have he : Cond.ram ψ \ S = Cond.ram η \ S := by
    apply Finset.ext
    intro v
    constructor
    · intro hv
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨by
        by_contra hn
        exact silent.mp ((h v h₂).trans (silent.mpr hn)) h₁,h₂⟩
    intro hv
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨by
      by_contra hn
      exact silent.mp ((h v h₂).symm.trans (silent.mpr hn)) h₁,h₂⟩
  exact equal_packets _ _ he (fun v hv _ => h v (mem_sdiff.mp hv).2)

namespace Section
variable (s : Section S n)

def combine (x : Packet n K) := ∏ v : x.1, s.lift v.val (x.2 v)

theorem combine_pow (x : Packet n K) (hx : Disjoint x.1 S) :
    s.combine x ^ n = 1 := by
  rw [combine,← prod_pow]
  exact prod_eq_one fun v _ => (s.ok _ (disjoint_left.mp hx v.property) (x.2 v)).1.1

theorem combine_other (x : Packet n K) (hx : Disjoint x.1 S)
    (hv : v ∉ S) (hm : v ∉ x.1) :
    reading v (s.combine x) = 1 := by
  rw [combine,map_prod]
  apply prod_eq_one
  intro u hu
  apply silent.mpr
  intro h
  have hh := (s.ok _ (disjoint_left.mp hx u.property) (x.2 u)).1.2 h
  exact hm ((mem_insert.mp hh).resolve_right hv ▸ u.property)

theorem combine_at (x : Packet n K) (hx : Disjoint x.1 S) (v : x.1) :
    reading v (s.combine x) = (x.2 v).val.val := by
  rw [combine,map_prod,prod_eq_single v]
  · exact (s.ok _ (disjoint_left.mp hx v.property) _).2
  · intro u _ hu
    apply silent.mpr
    intro h
    have hh := (s.ok _ (disjoint_left.mp hx u.property) (x.2 u)).1.2 h
    exact hu (Subtype.ext ((mem_insert.mp hh).resolve_right
      (disjoint_left.mp hx v.property)).symm)
  · simp

theorem remainder (ψ : Hecke K) (h : ψ^n = 1) :
    ψ / s.combine (packet S ψ h) ∈ allowed S n := by
  have hd : Disjoint (packet S ψ h).1 S := sdiff_disjoint
  refine ⟨by rw [div_pow,h,s.combine_pow _ hd,div_one],?_⟩
  intro v hv
  by_contra hn
  apply (silent.mp ?_) hv
  rw [map_div,div_eq_one]
  by_cases hm : v ∈ (packet S ψ h).1
  · exact (s.combine_at _ hd ⟨v,hm⟩).symm
  rw [s.combine_other _ hd hn hm]
  exact silent.mpr fun h => hm (mem_sdiff.mpr ⟨h,hn⟩)

end Section
end Ray
end MRField
#print axioms MRField.Ray.Section.remainder
