import Bridge.QuotientRank
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Integral traces from cyclic quotient fields

For a finite abelian group G, every element of a G-module is
a rational linear combination of elements fixed by kernels of
cyclic quotients, expressed here by clearing denominators.

The key relation holds in every additive group. If S is the
subgroup killed by a prime p with |S| > p, sum the p-term orbit
traces over the nonidentity elements of S and subtract p-1 times
the trace of S itself. This leaves |S|-p times the initial element.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6500
namespace ECPoints.CyclicRank
open Function
open scoped Classical
variable {G M : Type} [CommGroup G] [Finite G] [AddCommGroup M]

abbrev roots (G : Type) [CommGroup G] (n : ℕ) : Subgroup G :=
  (powMonoidHom n).ker

omit [Finite G] in
lemma roots_pow {n : ℕ} (x : roots G n) : x ^ n = 1 := by
  apply Subtype.ext
  exact x.property

lemma roots_mul (a b : ℕ) :
    Nat.card (roots G (a*b)) ≤ Nat.card (roots G a) * Nat.card (roots G b) := by
  let f := (powMonoidHom (α := G) b).comp (roots G (a*b)).subtype
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
  refine Nat.mul_le_mul ?_ ?_
  · have hle : f.range ≤ roots G a := by
      rintro _ ⟨x,rfl⟩
      change (x.val ^ b) ^ a = 1
      rw [← pow_mul,mul_comm b a]
      exact x.property
    exact Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hle)
  · let e : f.ker → roots G b := fun x => ⟨x.val.val,x.property⟩
    exact Nat.card_le_card_of_injective e fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun x : roots G b => x.val) h))

lemma noncyclic (h : ¬ IsCyclic G) :
    ∃ p : ℕ, p.Prime ∧ p < Nat.card (roots G p) := by
  by_contra! bad
  apply h
  let := Fintype.ofFinite G
  suffices bound : ∀ n : ℕ, 0 < n → Nat.card (roots G n) ≤ n by
    apply isCyclic_of_card_pow_eq_one_le
    intro n hn
    have hc : Nat.card (roots G n) = Finset.card {x : G | x ^ n = 1} := by
      change Nat.card {x : G // x ^ n = 1} = _
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact hc ▸ bound n hn
  intro n
  induction n using Nat.recOnMul with
  | zero => simp
  | one =>
    intro _
    have he : roots G 1 = ⊥ := by
      ext x
      change x ^ 1 = 1 ↔ x = 1
      rw [pow_one]
    rw [he]
    simp
  | prime p hp => exact fun _ => bad p hp
  | mul a b ha hb =>
    intro hp
    have pa : 0 < a := Nat.pos_of_ne_zero (fun h => by simp [h] at hp)
    have pb : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at hp)
    exact (roots_mul a b).trans (Nat.mul_le_mul (ha pa) (hb pb))

lemma pow_bijective {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hip : i < p) :
    Bijective (fun x : roots G p => x^i) := by
  refine Finite.injective_iff_bijective.mp ?_
  intro x y he
  have hd : orderOf (x/y) ∣ p := orderOf_dvd_of_pow_eq_one (roots_pow _)
  have he' : orderOf (x/y) ∣ i :=
    orderOf_dvd_of_pow_eq_one (by rw [div_pow,show x ^ i = y ^ i from he,div_self'])
  rcases (Nat.dvd_prime hp).mp hd with h|h
  · exact div_eq_one.mp (orderOf_eq_one_iff.mp h)
  · rw [h] at he'
    exact (hip.not_ge (Nat.le_of_dvd hi he')).elim

def trace (p : ℕ) (f : G → M) (x : G) := ∑ i ∈ Finset.range p, f (x ^ i)

theorem trace_sum {p : ℕ} [Fintype (roots G p)] (hp : p.Prime)
    (f : roots G p → M) :
    (∑ x, trace p f x) = Nat.card (roots G p) • f 1 + (p-1) • ∑ x, f x := by
  have hz : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
  unfold trace
  rw [Finset.sum_comm,← Finset.add_sum_erase _ _ hz]
  congr 1
  · simp only [pow_zero,Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card]
  · have h : ∀ i ∈ (Finset.range p).erase 0, (∑ x, f (x^i)) = ∑ x, f x := by
      intro i hi
      obtain ⟨hi,hlt⟩ := Finset.mem_erase.mp hi
      exact (Equiv.ofBijective _ (pow_bijective hp (Nat.pos_of_ne_zero hi)
        (Finset.mem_range.mp hlt))).sum_comp f
    rw [Finset.sum_congr rfl h,Finset.sum_const,Finset.card_erase_of_mem hz,
      Finset.card_range]

theorem trace_identity {p : ℕ} [Fintype (roots G p)] [DecidableEq (roots G p)] (hp : p.Prime)
    (h : p ≤ Nat.card (roots G p)) (f : roots G p → M) :
    (Nat.card (roots G p) - p) • f 1 =
      (∑ x ∈ Finset.univ.erase 1, trace p f x) - (p-1) • ∑ x, f x := by
  have e := (Finset.sum_erase_add Finset.univ (trace p f) (Finset.mem_univ 1)).trans
    (trace_sum hp f)
  rw [show trace p f 1 = p • f 1 by simp [trace]] at e
  rw [sub_nsmul _ h,← sub_eq_add_neg]
  have e' := congrArg (· - p • f 1 - (p-1) • ∑ x, f x) e
  simpa only [add_sub_cancel_right,add_sub_right_comm] using e'.symm

omit [Finite G] in
lemma trace_shift {p : ℕ} (f : G → M) (x : G) (hx : x ^ p = 1) :
    trace p (fun y => f (x*y)) x = trace p f x := by
  apply sub_eq_zero.mp
  unfold trace
  rw [← Finset.sum_sub_distrib]
  simpa only [pow_succ',hx,pow_zero,sub_self] using Finset.sum_range_sub (fun i => f (x ^ i)) p

def sat (A : AddSubgroup M) : AddSubgroup M where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ n • x ∈ A}
  zero_mem' := ⟨1,one_pos,by simp⟩
  add_mem' {x y} hx hy := by
    obtain ⟨n,hn,hx⟩ := hx
    obtain ⟨m,hm,hy⟩ := hy
    refine ⟨n*m,Nat.mul_pos hn hm,?_⟩
    rw [smul_add]
    apply A.add_mem
    · rw [mul_comm,mul_smul]
      exact A.nsmul_mem hx m
    · rw [mul_smul]
      exact A.nsmul_mem hy n
  neg_mem' {x} hx := by
    obtain ⟨n,hn,hx⟩ := hx
    exact ⟨n,hn,by rw [smul_neg];exact A.neg_mem hx⟩

lemma sat_cancel {A : AddSubgroup M} {x : M} {n : ℕ} (hn : 0 < n)
    (h : n • x ∈ sat A) : x ∈ sat A := by
  obtain ⟨m,hm,hx⟩ := h
  exact ⟨m*n,Nat.mul_pos hm hn,by rw [mul_smul];exact hx⟩

variable (ρ : G →* AddMonoid.End M) (A : AddSubgroup M)

/-- The subgroup fixing the element itself, before any torsion quotient. -/
def stabilizer (x : M) : Subgroup G where
  carrier := {g | ρ g x = x}
  one_mem' := by
    change ρ 1 x = x
    rw [map_one]
    rfl
  mul_mem' {g h} hg hh := by
    change ρ (g*h) x = x
    rw [map_mul]
    change ρ g (ρ h x) = x
    rw [show ρ h x = x from hh]
    exact hg
  inv_mem' {g} hg := by
    change ρ g⁻¹ x = x
    calc
      _ = ρ g⁻¹ (ρ g x) := congrArg (ρ g⁻¹) (show ρ g x = x from hg).symm
      _ = ρ (g⁻¹*g) x := by rw [map_mul]; rfl
      _ = x := by rw [inv_mul_cancel,map_one]; rfl

omit [Finite G] in
lemma exists_orbit (H : Subgroup G) (x : M) (hx : H ≤ stabilizer ρ x) :
    ∃ f : (G ⧸ H) → M, f 1 = x ∧ ∀ g : G, ∀ t, ρ g (f t) = f (QuotientGroup.mk' H g * t) := by
  let q := QuotientGroup.mk' H
  choose s hs using QuotientGroup.mk'_surjective H
  let f : (G ⧸ H) → M := fun t => ρ (s t) x
  have h (g : G) : f (q g) = ρ g x := by
    have eq : g⁻¹ * s (q g) ∈ H := QuotientGroup.eq.mp (hs (q g)).symm
    have he : ρ (g⁻¹ * s (q g)) x = x := hx eq
    calc
      _ = ρ (g * (g⁻¹ * s (q g))) x := by rw [mul_inv_cancel_left]
      _ = ρ g (ρ (g⁻¹ * s (q g)) x) := by rw [map_mul]; rfl
      _ = _ := congrArg (ρ g) he
  refine ⟨f,?_,?_⟩
  · rw [← map_one q,h,map_one]
    rfl
  · intro g t
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective H t
    rw [← map_mul,h,h,map_mul]
    rfl

omit [Finite G] in
lemma exists_on_roots (H : Subgroup G) (x : M) (hx : H ≤ stabilizer ρ x) (p : ℕ) :
    ∃ f : roots (G ⧸ H) p → M, f 1 = x ∧
      ∀ g : G, ∀ a : roots (G ⧸ H) p, QuotientGroup.mk' H g = a.val →
        ∀ t, ρ g (f t) = f (a*t) := by
  obtain ⟨f,hf,h⟩ := exists_orbit ρ H x hx
  refine ⟨fun y => f y.val,hf,fun g a hg t => ?_⟩
  rw [h,hg]
  rfl

/-- A maximal stabilizer of a nonzero class modulo the saturation
has cyclic quotient. The proof needs only the integral trace relation. -/
theorem maximal_cyclic (H : Subgroup G) (x : M) (hx : H ≤ stabilizer ρ x)
    (hne : x ∉ sat A)
    (maximal : ∀ y ∉ sat A, H ≤ stabilizer ρ y → stabilizer ρ y ≤ H) :
    IsCyclic (G ⧸ H) := by
  by_contra nc
  obtain ⟨p,hp,ht⟩ := noncyclic nc
  let T := roots (G ⧸ H) p
  let := Fintype.ofFinite T
  obtain ⟨f,hf,ha⟩ := exists_on_roots ρ H x hx p
  have hfixed (g : G) (hg : g ∈ H) (a : T) : ρ g (f a) = f a := by
    rw [ha g 1 ((QuotientGroup.eq_one_iff g).mpr hg),one_mul]
  have kill (y : M) (hy : H ≤ stabilizer ρ y)
      (a : T) (hna : a ≠ 1)
      (fix : ∀ g : G, QuotientGroup.mk' H g = a.val → ρ g y = y) : y ∈ sat A := by
    obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective H a.val
    by_contra ny
    have hm : g ∈ H := maximal y ny hy (fix g hg)
    exact hna (Subtype.ext (hg.symm.trans ((QuotientGroup.eq_one_iff g).mpr hm)))
  have hfT : ∑ a : T, f a ∈ sat A := by
    have hcard : 1 < Fintype.card T := by
      rw [← Nat.card_eq_fintype_card]
      exact hp.one_lt.trans ht
    let : Nontrivial T := Fintype.one_lt_card_iff_nontrivial.mp hcard
    obtain ⟨a,hna⟩ := exists_ne (1 : T)
    refine kill _ ?_ a hna ?_
    · intro g hg
      change ρ g (∑ a : T, f a) = _
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => hfixed g hg i)
    · intro g hg
      rw [map_sum]
      exact (Finset.sum_congr rfl (fun i _ => ha g a hg i)).trans
        (Equiv.sum_comp (Equiv.mulLeft a) f)
  have htr : ∑ a ∈ Finset.univ.erase (1 : T), trace p f a ∈ sat A := by
    refine (sat A).sum_mem (fun a ha' => kill _ ?_ a (Finset.mem_erase.mp ha').1 ?_)
    · intro g hg
      change ρ g (trace p f a) = _
      unfold trace
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => hfixed g hg _
    · intro g hg
      unfold trace
      rw [map_sum]
      exact (Finset.sum_congr rfl (fun i _ => ha g a hg (a^i))).trans
        (trace_shift f a (roots_pow _))
  apply hne
  rw [← hf]
  apply sat_cancel (Nat.sub_pos_of_lt ht)
  rw [trace_identity hp ht.le]
  exact (sat A).sub_mem htr ((sat A).nsmul_mem hfT _)

theorem generated_by_cyclic
    (h : ∀ H : Subgroup G, IsCyclic (G ⧸ H) →
      ∀ x : M, (∀ g ∈ H, ρ g x = x) → x ∈ sat A) : ∀ x, x ∈ sat A := by
  intro x
  by_contra hx
  let S := {H : Subgroup G | ∃ y ∉ sat A, H ≤ stabilizer ρ y}
  have hS : S.Nonempty := ⟨⊥,x,hx,bot_le⟩
  obtain ⟨H,⟨y,hy,hfix⟩,hm⟩ := (Set.toFinite S).exists_maximal hS
  have hc := maximal_cyclic ρ A H y hfix hy fun z hz hs => hm ⟨z,hz,le_rfl⟩ hs
  exact hy (h H hc y fun _ hg => hfix hg)

theorem rank_from_cyclic {N : Type} [AddCommGroup N] [Module.Finite ℤ M]
    (f : N →+ M) (hf : Injective f)
    (h : ∀ H : Subgroup G, IsCyclic (G ⧸ H) →
      ∀ x : M, (∀ g ∈ H, ρ g x = x) → ∃ k : ℕ, 0 < k ∧ k • x ∈ f.range) :
    Module.rank ℤ M = Module.rank ℤ N :=
  FG.rank_of_multiples f hf (generated_by_cyclic ρ f.range h)

end ECPoints.CyclicRank

#print axioms ECPoints.CyclicRank.trace_identity
#print axioms ECPoints.CyclicRank.generated_by_cyclic
#print axioms ECPoints.CyclicRank.rank_from_cyclic
