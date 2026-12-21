import Selmer.SwitchRing
import Mathlib.Algebra.Group.Nat.Units
import Mathlib.Data.Nat.Choose.Sum

/-!
# The common residue of switch evaluations

Let the coefficient ring have a surjection to a field of characteristic p
with nilpotent kernel. If every element of the finite abelian group has
p-power order, every character specializes to the trivial character over
the residue field. The same is true in any field quotient of the group
algebra, proving that the augmentation followed by reduction has the unique
maximal ideal as kernel. Finiteness gives a nilpotence bound.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing

variable {p : ℕ}

private theorem choose_dvd (hp : Irreducible p) {m : ℕ}
    (hm : m ≠ 0) (hlt : m < p) : p ∣ p.choose m := by
  have hc : p.Coprime m := by
    obtain ⟨a,ha⟩ := Nat.gcd_dvd_left p m
    rcases hp.isUnit_or_isUnit ha with h | h
    · exact Nat.isUnit_iff.mp h
    · rw [Nat.isUnit_iff.mp h,mul_one] at ha
      exact (Nat.not_le_of_lt hlt (Nat.le_of_dvd (Nat.pos_of_ne_zero hm)
        (ha.symm ▸ Nat.gcd_dvd_right p m))).elim
  apply hc.dvd_of_dvd_mul_right
  cases p with
  | zero => exact (hp.ne_zero rfl).elim
  | succ n =>
    cases m with
    | zero => exact (hm rfl).elim
    | succ i => exact ⟨n.choose i,(Nat.succ_mul_choose_eq n i).symm⟩

variable {k : Type*} [Field k]

private theorem pow_add_one (hp : Irreducible p) (hc : (p : k) = 0) (x : k) :
    (x + 1) ^ p = x ^ p + 1 := by
  rw [add_pow,Finset.sum_range_succ,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hp.ne_zero))]
  · simp [add_comm]
  · intro m hm h
    obtain ⟨a,ha⟩ := choose_dvd hp h (Finset.mem_range.mp hm)
    rw [ha,Nat.cast_mul,hc,zero_mul,mul_zero]

/-- In characteristic p the only p-power root of unity is one. -/
theorem root_eq_one (hp : Irreducible p) (hc : (p : k) = 0)
    {x : k} {e : ℕ} (h : x ^ (p ^ e) = 1) : x = 1 := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    apply ih
    rw [pow_succ,pow_mul] at h
    have z := pow_add_one hp hc (x ^ (p ^ e) - 1)
    rw [sub_add_cancel,h] at z
    exact sub_eq_zero.mp (pow_eq_zero (n := p) (add_right_cancel (z.symm.trans (zero_add 1).symm)))

variable {R G : Type*} [CommRing R] [CommGroup G] [Fintype G] [DecidableEq G]

/-- Residue at the trivial character. -/
def residue (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (ρ : R →+* k) : GroupRing R G →+* k := ρ.comp (aug G)

variable {ρ : R →+* k}

theorem residue_surjective (hρ : Function.Surjective ρ) :
    Function.Surjective (residue G ρ) :=
  hρ.comp (eval_surjective (1 : G →* R))

theorem maximal (hρ : Function.Surjective ρ) : (RingHom.ker (residue G ρ)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (residue_surjective hρ)

@[simp] theorem residue_term (g : G) (a : R) : residue G ρ (term g a) = ρ a := by
  rw [residue,RingHom.comp_apply,aug_term]

theorem residue_star [StarRing R] (h : ∀ a, ρ (star a) = ρ a) (x : GroupRing R G) :
    residue G ρ (star x) = residue G ρ x := by
  induction x using induction_on with
  | single g a => rw [star_term,residue_term,residue_term,h]
  | add x y hx hy => rw [star_add,map_add,map_add,hx,hy]

theorem fix [StarRing R] (h : ∀ a, ρ (star a) = ρ a) (x : GroupRing R G) :
    Ideal.Quotient.mk (RingHom.ker (residue G ρ)) (star x) =
      Ideal.Quotient.mk (RingHom.ker (residue G ρ)) x := by
  rw [Ideal.Quotient.eq,RingHom.mem_ker,map_sub,sub_eq_zero]
  exact residue_star h x

variable (hp : Irreducible p) (hG : ∀ g : G, ∃ e : ℕ, g ^ (p ^ e) = 1)

include hp hG in
/-- Every character has the same residual evaluation. -/
theorem eval_residue (hc : (p : k) = 0) (χ : G →* R) (x : GroupRing R G) :
    ρ (eval χ x) = residue G ρ x := by
  induction x using induction_on with
  | single g a =>
    obtain ⟨e,he⟩ := hG g
    have h : ρ (χ g) = 1 := root_eq_one hp hc (e := e) (by
      rw [← map_pow,← map_pow,he,map_one,map_one])
    rw [eval_term,map_mul,h,mul_one,residue_term]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

include hp hG in
theorem eval_comp (hc : (p : k) = 0) (χ : G →* R) :
    ρ.comp (eval χ) = residue G ρ :=
  RingHom.ext (eval_residue hp hG hc χ)

variable {n : ℕ} (hc : (p : k) = 0) (hρ : Function.Surjective ρ)
  (hn : RingHom.ker ρ ^ n = ⊥)

include hp hG hc hρ hn in
/-- Any field quotient kills the coefficient ideal and all [g] - 1.
In particular, its kernel is completely determined. -/
theorem field_kernel {K : Type*} [Field K] (q : GroupRing R G →+* K) :
    RingHom.ker q = RingHom.ker (residue G ρ) := by
  let π := q.comp (scalar G)
  have le : RingHom.ker ρ ≤ RingHom.ker π := by
    intro a ha
    have h := Ideal.pow_mem_pow ha n
    rw [hn,Ideal.mem_bot] at h
    apply RingHom.mem_ker.mpr
    apply pow_eq_zero (n := n)
    rw [← map_pow,h,map_zero]
  have eq := (RingHom.ker_isMaximal_of_surjective ρ hρ).eq_of_le (RingHom.ker_ne_top π) le
  have char : (p : K) = 0 := by
    have h : (p : R) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr (by rw [map_natCast,hc])
    simpa only [map_natCast] using RingHom.mem_ker.mp (le h)
  have e (x : GroupRing R G) : q x = π (aug G x) := by
    induction x using induction_on with
    | single g a =>
      obtain ⟨d,hd⟩ := hG g
      have h : q (gen R g) = 1 := root_eq_one hp char (e := d) (by
        rw [← map_pow,← map_pow,hd,map_one,map_one])
      rw [aug_term,term_eq,map_mul,h,mul_one]
      rfl
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  ext x
  rw [RingHom.mem_ker,e,← RingHom.mem_ker,← eq]
  rfl

include hp hG hc hρ hn in
theorem unique_maximal (I : Ideal (GroupRing R G)) [I.IsMaximal] :
    I = RingHom.ker (residue G ρ) := by
  letI := Ideal.Quotient.field I
  rw [← field_kernel hp hG hc hρ hn (Ideal.Quotient.mk I)]
  ext x
  rw [RingHom.mem_ker,Ideal.Quotient.eq_zero_iff_mem]

include hp hG hc hρ hn in
theorem unit (x : GroupRing R G) (hx : residue G ρ x ≠ 0) : IsUnit x := by
  by_contra h
  obtain ⟨I,hI,le⟩ := Ideal.exists_le_maximal (Ideal.span {x})
    (fun t => h (Ideal.span_singleton_eq_top.mp t))
  have m : x ∈ I := le (Ideal.subset_span (Set.mem_singleton x))
  rw [unique_maximal hp hG hc hρ hn I] at m
  exact hx (RingHom.mem_ker.mp m)

include hp hG hc hρ hn in
/-- Nilpotence of the common maximal ideal. The bound is uniform in the
character and only uses finiteness after the field-quotient argument. -/
theorem nilpotent [Finite R] :
    RingHom.ker (residue G ρ) ^ Nat.card (GroupRing R G) = ⊥ :=
  ProjectiveTables.JetRing.ker_nilpotent (unit hp hG hc hρ hn)

end Selmer.SwitchRing

#print axioms Selmer.SwitchRing.root_eq_one
#print axioms Selmer.SwitchRing.eval_residue
#print axioms Selmer.SwitchRing.eval_comp
#print axioms Selmer.SwitchRing.residue_star
#print axioms Selmer.SwitchRing.maximal
#print axioms Selmer.SwitchRing.fix
#print axioms Selmer.SwitchRing.field_kernel
#print axioms Selmer.SwitchRing.unique_maximal
#print axioms Selmer.SwitchRing.unit
#print axioms Selmer.SwitchRing.nilpotent
