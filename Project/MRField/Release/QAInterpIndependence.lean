import MRField.Release.QAInterpMarkOrder

/-! The detecting lists use only common data. In particular the choice
of a prolongation at a moving option need not be shared by another
option over the same prime. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace QAInterp
open MRField MRField.Orbit MRField.Sampling
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Local
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {p t m l d : ℕ} [hp : Fact p.Prime]
  {A : SAV.AbVar k} {φ : SAV.GK k →* Indices p t} {hc : IsLocallyConstant φ}
  {V : Type} {places : V → Set (SAV.GK k)} {ψ : V → SAV.GK k → Indices p t}
  {I : Set (SAV.GK k)} {z : SAV.GK k → Change.fibre A p t k}
  {D : Marks k} {w : Site k}

omit [NumberField k] in
theorem conjugate_zero (hz : z ∈ First A places ψ I φ hc)
    {a g : SAV.GK k} (good : Quiet A p (a*g*a⁻¹)) (e : z (a*g*a⁻¹) = 0) :
    z g = 0 := by
  let ρ := Change.model A φ hc
  have h := hz.1.2 (a*g*a⁻¹) a
  rw [inv_mul_cancel_right,hz.1.2 a g,e,first_fixed hz good,zero_add] at h
  have zero : ρ.act a (z g) = 0 := add_left_cancel (h.trans (add_zero _).symm)
  calc
    z g = ρ.act a⁻¹ (ρ.act a (z g)) := by rw [← end_mul,← map_mul,inv_mul_cancel,map_one]; rfl
    _ = 0 := by rw [zero,map_zero]

theorem first_all_inertia (hz : z ∈ First A places ψ I φ hc)
    (safe : Safe A p w.resPrime) (read : ReadsP p D w) (mark : D.τ w ∈ I)
    {q : Nat.Primes} (ι : qbar →+* Qpbar q.val)
    (above : finPlace (Arch.number k) ι = w) :
    ∀ g ∈ Ambient.inertiaRegion ι k, z g = 0 := by
  have chosen : Ambient.inertiaRegion (D.emb w) k ≤ zeroGroup hz.1 := by
    apply read _ (open_zeroGroup hz.1) _ (hz.2.2.2 _ mark)
    rintro _ ⟨u,hu,rfl⟩
    have good : Quiet A p ((Arch.group k).symm u) :=
      safe (D.emb w) _ (by rwa [MulEquiv.apply_symm_apply])
    exact (crossed_pow hz.1 (first_fixed hz good) p).trans (first_killed hz _)
  obtain ⟨a,ha⟩ := exists_conjFrob (above.trans (D.above w).symm)
  rintro _ ⟨u,hu,rfl⟩
  let b := (Arch.group k).symm a
  let g := (Arch.group k).symm u
  have h : Arch.group k (b*g*b⁻¹) ∈ inertiaAt (Arch.number k) (D.emb w) := by
    unfold b g
    rw [map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
    exact (ha.inertia _).mp hu
  exact conjugate_zero hz (safe (D.emb w) _ h) (chosen ⟨_,h,(Arch.group k).symm_apply_apply _⟩)

open Primes Auxiliary Primes.Cells
variable {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
    {s : Setup h (p^(m+1))} {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
    {a b U ε : ℝ} {x i J : ℕ}
    {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
    {r : e.Axes l} (D E : Marks k) (F : r.Panel e.event)
    (j : Fin l) (ht : t ≤ m) (ref : F.Vertex) (side : Bool)

def ReadsOn := ∀ w ∉ fixed F, ReadsP p D w

theorem reads_on (tame : TameOn D F) : ReadsOn D F := by
  intro w hw
  exact reads_of_detect (tame w hw) fun h =>
    s.fixed.regular.tame w (fun he => hw (.inl he))
      (h.trans (dvd_pow_self p (Nat.succ_ne_zero m)))

theorem pool_le (reserve : bad A p ⊆ s.S) (read : ReadsOn D F) :
    pool A places ψ (awayTests D F) ≤ pool A places ψ (awayTests E F) := by
  intro z hz
  obtain ⟨y,hy,x,hx,he⟩ := first_lift A places ψ (awayTests D F)
    (1 : SAV.GK k →* Indices p t) (IsLocallyConstant.const _) ⟨z,hz⟩
  obtain ⟨v,⟨⟨hl,_⟩,eq⟩,rfl⟩ := Submodule.mem_map.mp hz
  refine Submodule.mem_map.mpr ⟨v,⟨⟨hl,?_⟩,eq⟩,rfl⟩
  refine (Submodule.mem_iInf _).mpr fun g => (Submodule.mem_iInf _).mpr fun hg => ?_
  change v g ∈ MRChecks.Power.multiples (Coeff.pi p t) 1 (Trace A p t)
  apply (value_zero _ 1).mp
  have same : (x g).val 1 = (v g).val 1 := (value_eq _ _ 1).mpr (congrFun hx g)
  rw [← same,← he]
  obtain ⟨w,hw,rfl⟩ := hg
  exact first_all_inertia hy (safe_out A fun h => hw (.inl (reserve h))) (read w hw)
    ⟨w,hw,rfl⟩ (E.emb w) (E.above w) _ (mark_mem E w)

theorem transfer_lists (reserve : bad A p ⊆ s.S) (read : ReadsOn D F)
    (same : ∀ w ∈ fixed F, D.emb w = E.emb w)
    {lists : Bool → Fin d → SAV.GK k} (ok : Lists E F j ht ref lists) :
    Lists D F j ht ref lists := by
  have he : support D F = support E F := by
    funext w
    unfold support dec
    rw [same w w.prop]
  intro b z hz h
  apply ok b _ _ h
  rw [← he]
  exact pool_le D E F reserve read hz

end QAInterp
#print axioms QAInterp.first_all_inertia
#print axioms QAInterp.pool_le
#print axioms QAInterp.transfer_lists
