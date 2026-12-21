import Bridge.Inertia

/-!
# A ramification criterion for descent of division points

For each rational prime p, the good-reduction inertia groups away
from p, including their conjugates, should generate the marking group.
The generating set can vary with p. This extends the two-prime argument
on page 25 of Mazur and Rubin, Diophantine stability, arXiv:1503.04642.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
namespace ECPoints.Ramification
open Marked Reduction IntermediateField WeierstrassCurve
open OAI.NumberTheory.RankCircuits.XL North Reef

variable (E : WeierstrassCurve ℚ)

def Good (q : Nat.Primes) : Prop :=
  ∃ W : WeierstrassCurve ℤ_[q], Hosts E W ∧ (shoal W).IsElliptic

def Fixed (P : geometric E) : Prop := ∀ g : GQ, onPoints E g P = P

def fixer (P : geometric E) : Subgroup GQ where
  carrier := {g | onPoints E g P = P}
  one_mem' := on_one E P
  mul_mem' {g h} hg hh := (on_mul E g h P).trans ((congrArg (onPoints E g) hh).trans hg)
  inv_mem' {g} hg := by
    change onPoints E g⁻¹ P = P
    calc
      _ = onPoints E g⁻¹ (onPoints E g P) := congrArg (onPoints E g⁻¹) (Eq.symm hg)
      _ = P := by rw [← on_mul, inv_mul_cancel, on_one]

theorem fixes_coordinates {P : geometric E} (B : Fields) (h : Reduction.field P ≤ B) :
    B.fixingSubgroup ≤ fixer E P := by
  intro g hg
  obtain ⟨hx,hy⟩ := (field_le P B).mp h
  apply Pt.ext
  · exact Pt.act_eq_zero _ _
  · exact (Pt.x_act _ _).trans ((B.mem_fixingSubgroup_iff g).mp hg _ hx)
  · exact (Pt.y_act _ _).trans ((B.mem_fixingSubgroup_iff g).mp hg _ hy)

theorem fixed_iff (P : geometric E) : Fixed E P ↔ Reduction.field P = ⊥ := by
  constructor
  · intro h
    rw [← le_bot_iff,field_le,mem_bot,mem_bot,InfiniteGalois.mem_range_algebraMap_iff_fixed,
      InfiniteGalois.mem_range_algebraMap_iff_fixed]
    exact ⟨fun g => (Pt.x_act _ _).symm.trans (congrArg Pt.x (h g)),
      fun g => (Pt.y_act _ _).symm.trans (congrArg Pt.y (h g))⟩
  · intro h g
    have hh := fixes_coordinates E ⊥ h.le
    rw [fixingSubgroup_bot] at hh
    exact hh (Subgroup.mem_top g)

theorem unramified [E.IsElliptic] (p q : Nat.Primes) (hne : q ≠ p) (hq : Good E q)
    (g : GLoc q) (hg : g ∈ inertia q) (P : geometric E) (hp : Fixed E (p.val • P)) :
    onPoints E (loc q g) P = P := by
  obtain ⟨W,hw,hgood⟩ := hq
  obtain ⟨f,hf,_,hi⟩ := reduce_both hw
  apply sub_eq_zero.mp
  apply hf _ p.val (fun h => hne (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp h)))
  · rw [smul_sub, ← map_nsmul,hp _,sub_self]
  · rw [map_sub,hi g hg,sub_self]

variable {G : Type*} [Group G] {F : Fields} [IsGalois ℚ F] (σ : Gal(F/ℚ) ≃* G)

def Generators (p : Nat.Primes) : Set G :=
  {x | ∃ q : Nat.Primes, q ≠ p ∧ Good E q ∧
    ∃ g ∈ inertia q, ∃ z : GQ, quotient σ (z⁻¹ * loc q g * z) = x}

def Generates : Prop := ∀ p, Subgroup.closure (Generators E σ p) = ⊤

theorem prime_step [E.IsElliptic] (h : Generates E σ) (p : Nat.Primes)
    (P : geometric E) (hF : F.fixingSubgroup ≤ fixer E P) (hp : Fixed E (p.val • P)) :
    Fixed E P := by
  have ht : (fixer E P).map (quotient σ) = ⊤ := by
    rw [eq_top_iff, ← h p, Subgroup.closure_le]
    rintro _ ⟨q,hne,hq,g,hg,z,rfl⟩
    refine ⟨z⁻¹ * loc q g * z,?_,rfl⟩
    change onPoints E (z⁻¹ * loc q g * z) P = P
    have hz : Fixed E (p.val • onPoints E z P) := by
      rw [← map_nsmul,hp z]
      exact hp
    rw [on_mul, on_mul, unramified E p q hne hq g hg _ hz,
      ← on_mul, inv_mul_cancel, on_one]
  have hk : (quotient σ).ker ≤ fixer E P := by rw [kernel]; exact hF
  have hh := Subgroup.comap_map_eq_self hk
  rw [ht, Subgroup.comap_top] at hh
  intro g
  change g ∈ fixer E P
  rw [← hh]
  exact Subgroup.mem_top _

theorem saturate [E.IsElliptic] (h : Generates E σ) (P : geometric E)
    (hF : F.fixingSubgroup ≤ fixer E P) (n : ℕ) (hn : 0 < n)
    (hf : Fixed E (n • P)) : Fixed E P := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · simpa [h1] using hf
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd h1
    have hm := Nat.pos_of_mul_pos_left hn
    apply ih m (lt_mul_of_one_lt_left hm hp.one_lt) hm
    apply prime_step E σ h ⟨p,hp⟩
    · intro g hg
      change onPoints E g (m • P) = m • P
      rw [map_nsmul,show onPoints E g P = P from hF hg]
    · rwa [mul_smul] at hf

theorem descend [E.IsElliptic] (h : Generates E σ) (x : Pt (spread E F))
    {n : ℤ} (hn : n ≠ 0) (hx : n • x ∈ (rational E F).range) :
    x ∈ (rational E F).range := by
  have he : Fixed E (n • into E F x) := by
    rw [← map_zsmul, fixed_iff, field_bot]
    exact hx
  rw [← field_bot F x, ← fixed_iff]
  refine saturate E σ h _ (fixes_coordinates E F ((field_iff _ F).mpr ⟨x,rfl⟩))
    n.natAbs (Int.natAbs_pos.mpr hn) ?_
  intro g
  rw [map_nsmul,← sub_eq_zero, ← smul_sub,natAbs_nsmul_eq_zero,smul_sub,
    ← map_zsmul,he g,sub_self]

def Twice (x : G) : Prop := ∃ q r, q ≠ r ∧ Good E q ∧ Good E r ∧
  x ∈ inertiaImage σ q ∧ x ∈ inertiaImage σ r

theorem twice (X : Set G) (hX : Subgroup.closure X = ⊤)
    (h : ∀ x ∈ X, Twice E σ x) : Generates E σ := by
  intro p
  rw [eq_top_iff, ← hX]
  apply Subgroup.closure_mono
  intro x hx
  obtain ⟨q,r,hne,hq,hr,h₁,h₂⟩ := h x hx
  have suff (s : Nat.Primes) (hs : s ≠ p) (hg : Good E s)
      (hu : x ∈ inertiaImage σ s) : x ∈ Generators E σ p := by
    obtain ⟨g,hg',rfl⟩ := hu
    exact ⟨s,hs,hg,g,hg',1,by simp⟩
  by_cases h : q = p
  · exact suff r (h ▸ hne.symm) hr h₂
  exact suff q h hq h₁

theorem onto [E.IsElliptic] [Module.Finite ℤ (Pt (spread E F))]
    (h : Generates E σ)
    (hr : Module.finrank ℤ (Pt (spread E ℚ)) = Module.finrank ℤ (Pt (spread E F))) :
    Function.Surjective (rational E F) := by
  intro x
  obtain ⟨n,hn,hx⟩ := Displacement.multiple (rational E F) (Pt.act_injective _) hr x
  exact descend E σ h x hn hx

end ECPoints.Ramification

#print axioms ECPoints.Ramification.unramified
#print axioms ECPoints.Ramification.prime_step
#print axioms ECPoints.Ramification.descend
#print axioms ECPoints.Ramification.twice
#print axioms ECPoints.Ramification.onto
