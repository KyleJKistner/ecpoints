import MRField.Release.QAInterpTame

/-! Detection on actual first-level cochains. Inertia at any site away
from the fixed support acts trivially on their values. One additional
Frobenius evaluation suffices for the full decomposition group. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace QAInterp
open MRField MRField.Orbit MRField.Sampling
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Local
open scoped Classical

section
variable {G T : Type} [Group G] [TopologicalSpace G] [AddCommGroup T]
  {ρ : DiscreteAction G T} {z : G → T}

theorem crossed_one (hz : ρ.crossed z) : z 1 = 0 := by
  have h := hz.2 1 1
  rw [one_mul,map_one,AddMonoid.End.one_apply] at h
  exact add_left_cancel ((add_zero _).trans h).symm

def zeroGroup (hz : ρ.crossed z) : Subgroup G where
  carrier := {g | z g = 0}
  one_mem' := crossed_one hz
  mul_mem' {g h} hg hh := by
    change z (g*h) = 0
    rw [hz.2,show z g = 0 from hg,show z h = 0 from hh,map_zero,zero_add]
  inv_mem' {g} hg := by
    have h := hz.2 g⁻¹ g
    rw [inv_mul_cancel,crossed_one hz,show z g = 0 from hg,map_zero,add_zero] at h
    exact h.symm

theorem open_zeroGroup (hz : ρ.crossed z) : IsOpen (zeroGroup hz : Set G) :=
  (hz.1.isClopen_fiber 0).2

theorem crossed_pow (hz : ρ.crossed z) {g : G}
    (fix : ∀ x, ρ.act g (z x) = z x) (n : ℕ) : z (g ^ n) = n • z g := by
  induction n with
  | zero => rw [pow_zero,crossed_one hz,zero_smul]
  | succ n ih => rw [pow_succ',hz.2,fix,ih,succ_nsmul,add_comm]
end

variable {k : Type} [Field k] [NumberField k]
  {p t m l : ℕ} [hp : Fact p.Prime]
  {A : SAV.AbVar k} {φ : SAV.GK k →* Indices p t} {hc : IsLocallyConstant φ}
  {V : Type} {places : V → Set (SAV.GK k)} {ψ : V → SAV.GK k → Indices p t}
  {I : Set (SAV.GK k)} {z : SAV.GK k → Change.fibre A p t k}

omit [NumberField k] in
theorem first_killed (hz : z ∈ First A places ψ I φ hc) (g : SAV.GK k) :
    p • z g = 0 := by
  have h : (Change.D A p t k ^ 1) (z g) = 0 := by rw [pow_one,hz.2.1]
  simpa only [pow_one] using (ramified p t (pointAction A k) φ hc).killed h

omit [NumberField k] in
theorem first_fixed (hz : z ∈ First A places ψ I φ hc) {g : SAV.GK k}
    (good : Quiet A p g) (x : SAV.GK k) : (Change.model A φ hc).act g (z x) = z x := by
  apply Subtype.ext
  funext i
  change (pointAction A k).act g ((z x).val ((φ g)⁻¹ * i)) = (z x).val i
  have same := Orbit.constant p t (hz.2.1 x)
  rw [same,same i]
  apply good _ 1
  have h : p • (z x).val 1 = 0 := congrFun (congrArg Subtype.val (first_killed hz x)) 1
  rw [pow_one,smul_sub,← map_nsmul,h,map_zero,sub_zero]

variable {D : Marks k} {w : Site k}

theorem first_inertia (hz : z ∈ First A places ψ I φ hc)
    (det : DetectsInertia D w) (safe : Safe A p w.resPrime)
    (tame : ¬ w.resPrime.val ∣ p) (mark : D.τ w ∈ I) :
    ∀ g ∈ Ambient.inertiaRegion (D.emb w) k, z g = 0 := by
  apply det (zeroGroup hz.1) (open_zeroGroup hz.1) p tame _ (hz.2.2.2 _ mark)
  rintro _ ⟨u,hu,rfl⟩
  have good : Quiet A p ((Arch.group k).symm u) :=
    safe (D.emb w) _ (by rwa [MulEquiv.apply_symm_apply])
  exact (crossed_pow hz.1 (first_fixed hz good) p).trans (first_killed hz _)

def frob (D : Marks k) (w : Site k) : SAV.GK k :=
  (Arch.group k).symm (arithFrobAt (Arch.number k) (D.emb w))

theorem full_dec (H : Subgroup (SAV.GK k)) (cl : IsClosed (H : Set (SAV.GK k)))
    (hi : Ambient.inertiaRegion (D.emb w) k ≤ H) (hf : frob D w ∈ H) :
    ∀ g ∈ dec D w, g ∈ H := by
  let U := H.comap (Arch.group k).symm.toMonoidHom
  have hu : IsClosed (U : Set (GK (Arch.number k))) := cl.preimage (Arch.continuous_back _)
  have hd : decompAt (Arch.number k) (D.emb w) ≤ U :=
    (arithFrobAt_spec _ _).decompAt_le hu
      (fun _ he => hi ⟨_,he,rfl⟩) (U.inv_mem hf)
  intro g hg
  have h : (Arch.group k).symm (Arch.group k g) ∈ H := hd hg
  rwa [MulEquiv.symm_apply_apply] at h

theorem first_decomp (hz : z ∈ First A places ψ I φ hc)
    (hi : ∀ g ∈ Ambient.inertiaRegion (D.emb w) k, z g = 0)
    (hf : z (frob D w) = 0) : ∀ g ∈ dec D w, z g = 0 :=
  full_dec (zeroGroup hz.1) (hz.1.1.isClosed_fiber 0) (fun g hg => hi g hg) hf

def Factors {L : Type} [Field L] [Algebra k L] (f : SAV.Lift k k L)
    (D : Marks k) (w : Site k) : Prop :=
  ∃ a : SAV.GK k, ∀ g, a * f.res g * a⁻¹ ∈ dec D w

theorem test_of_factors {L : Type} [Field L] [Algebra k L] (f : SAV.Lift k k L)
    (h : Factors f D w) (hz : (Change.model A φ hc).crossed z)
    (bdy : ∃ y, ∀ g ∈ dec D w, z g = (Change.model A φ hc).boundary y g) :
    z ∈ Change.test A φ hc f := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨y,hy⟩ := bdy
  let ρ := Change.model A φ hc
  refine ⟨Change.embed A p t f (ρ.act a⁻¹ (y + z a)),funext fun g => ?_⟩
  rw [← Change.map_boundary A f φ hc]
  exact congrArg (Change.embed A p t f) (conjugate ρ hz a _ y (hy _ (ha g))).symm

open Primes Auxiliary Primes.Cells
variable {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
    {s : Setup h (p^(m+1))} {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
    {a b U ε : ℝ} {x i J : ℕ}
    {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
    {r : e.Axes l} (D : Marks k) (F : r.Panel e.event)

def TameOn := ∀ w ∉ fixed F, DetectsInertia D w

theorem panel_tame : TameOn (tameMarks k) F :=
  fun _ hw => tameMarks_detect (s := s) fun he => hw (.inl he)

def frobs (v : F.Vertex) (j : Fin l) := frob D (F.prime (v j))

theorem panel_unram (reserve : bad A p ⊆ s.S) (tame : TameOn D F)
    (hz : z ∈ First A places ψ (awayTests D F) φ hc)
    (hw : w ∉ fixed F) : ∀ g ∈ Ambient.inertiaRegion (D.emb w) k, z g = 0 := by
  have hs : w ∉ s.S := fun h => hw (.inl h)
  exact first_inertia hz (tame w hw) (safe_out A (fun hb => hs (reserve hb)))
    (fun h => s.fixed.regular.tame w hs (dvd_trans h (dvd_pow_self p (Nat.succ_ne_zero m))))
    ⟨w,hw,rfl⟩

theorem moving_zero (reserve : bad A p ⊆ s.S) (tame : TameOn D F)
    (hz : z ∈ First A places ψ (awayTests D F) φ hc)
    (v : F.Vertex) (hf : ∀ j, z (frobs D F v j) = 0)
    (j : Fin l) : ∀ g ∈ dec D (F.prime (v j)), z g = 0 :=
  first_decomp hz (panel_unram D F reserve tame hz (prime_out F (v j))) (hf j)

theorem moving_test (reserve : bad A p ⊆ s.S) (tame : TameOn D F)
    (hz : z ∈ First A places ψ (awayTests D F) φ hc)
    (v : F.Vertex) (hf : ∀ j, z (frobs D F v j) = 0)
    (j : Fin l) {L : Type} [Field L] [Algebra k L] (f : SAV.Lift k k L)
    (hab : Factors f D (F.prime (v j))) : z ∈ Change.test A φ hc f := by
  apply test_of_factors f hab hz.1
  refine ⟨0,fun g hg => ?_⟩
  rw [moving_zero D F reserve tame hz v hf j g hg,DiscreteAction.boundary,map_zero,sub_zero]

end QAInterp
#print axioms QAInterp.first_inertia
#print axioms QAInterp.full_dec
#print axioms QAInterp.test_of_factors
#print axioms QAInterp.panel_tame
#print axioms QAInterp.panel_unram
#print axioms QAInterp.moving_test
