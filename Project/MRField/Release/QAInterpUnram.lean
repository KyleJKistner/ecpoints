import MRField.Release.QAInterpSolve

/-! A cocycle trivial on pointed inertia is a local boundary if
Frobenius has finite fixed primary torsion after killing the twist. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QAInterp
open MRField MRField.Orbit
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k)
    {p t : ℕ} [hp : Fact p.Prime]
    {φ : SAV.GK k →* Indices p t} {hc : IsLocallyConstant φ}

def fixedPoints (p : ℕ) (g : SAV.GK k) : Set (Geom A) :=
  {x | (∃ n : ℕ, (p^n) • x = 0) ∧ (pointAction A k).act g x = x}

omit [NumberField k] hp in
theorem twist_exponent (ψ : SAV.GK k →* Indices p t) (g : SAV.GK k) :
    ψ (g ^ (p^(t+1))) = 1 := by
  rw [map_pow]
  exact Subtype.ext ((mem_rootsOfUnity ..).mp (ψ g).prop)

omit [NumberField k] in
theorem finite_twisted (hc : IsLocallyConstant φ) (g : SAV.GK k)
    (bound : (fixedPoints A p (g ^ (p^(t+1)))).Finite) :
    (fixedPrimary (Change.D A p t k) ((Change.model A φ hc).act g - 1)).Finite := by
  let ρ := Change.model A φ hc
  let X := fixedPrimary (Change.D A p t k) (ρ.act g - 1)
  let Y := fixedPoints A p (g ^ (p^(t+1)))
  have : Finite Y := bound.to_subtype
  have mem (x : X) (i : Indices p t) : x.val.val i ∈ Y := by
    obtain ⟨n,hn⟩ := x.prop.1
    have kill := (ramified p t (pointAction A k) φ hc).killed ((level.mem _ _).mp hn)
    refine ⟨⟨n,congrFun (congrArg Subtype.val kill) i⟩,?_⟩
    have e : ρ.act g x.val = x.val := sub_eq_zero.mp x.prop.2
    have he (a : ℕ) : ρ.act (g ^ a) x.val = x.val := by
      induction a with
      | zero => rw [pow_zero,map_one]; rfl
      | succ a ih => rw [pow_succ g a,map_mul,end_mul,e,ih]
    have h := congrFun (congrArg Subtype.val (he (p^(t+1)))) i
    change (pointAction A k).act _ (x.val.val ((φ _)⁻¹ * i)) = _ at h
    rwa [twist_exponent,inv_one,one_mul] at h
  let f (x : X) (i : Indices p t) : Y := ⟨x.val.val i,mem x i⟩
  apply Set.finite_coe_iff.mp
  exact Finite.of_injective f fun x y h => Subtype.ext (Subtype.ext
    (funext fun i => congrArg (fun u : Y => u.val) (congrFun h i)))

theorem frob_solve (hc : IsLocallyConstant φ) (g : SAV.GK k)
    (bound : (fixedPoints A p (g ^ (p^(t+1)))).Finite)
    (x : Change.fibre A p t k) {n : ℕ} (hx : x ∈ level (Change.D A p t k) n) :
    ∃ (m : ℕ) (y : Change.fibre A p t k), (p^m) • y = 0 ∧
      (Change.model A φ hc).boundary y g = x := by
  let ρ := Change.model A φ hc
  let R := ramified p t (pointAction A k) φ hc
  have c : Commute (ρ.act g - 1) (Change.D A p t k) :=
    (R.stable g).sub_left (Commute.one_left _)
  obtain ⟨m,y,hy,h⟩ := solve_primary _ _ c (delta_surj _ _ A) (finite_level _ _ A)
    (finite_twisted A hc g bound) hx
  exact ⟨m,y,R.killed ((level.mem _ _).mp hy),h⟩

omit [NumberField k] in
theorem good_fixed {g : SAV.GK k} (hc : IsLocallyConstant φ)
    (good : Quiet A p g) (triv : φ g = 1)
    {m : ℕ} {y : Change.fibre A p t k} (kill : (p^m) • y = 0) :
    (Change.model A φ hc).act g y = y := by
  apply Subtype.ext
  funext i
  change (pointAction A k).act g (y.val ((φ g)⁻¹ * i)) = y.val i
  rw [triv,inv_one,one_mul]
  apply good _ m
  have e : (p^m) • y.val i = 0 := congrFun (congrArg Subtype.val kill) i
  rw [smul_sub,← map_nsmul,e,map_zero,sub_zero]

variable {D : Marks k} {w : Site k} {z : SAV.GK k → Change.fibre A p t k}

theorem unram_boundary (hz : (Change.model A φ hc).crossed z)
    {n : ℕ} (hx : z (frob D w) ∈ level (Change.D A p t k) n)
    (safe : Safe A p w.resPrime)
    (bound : (fixedPoints A p ((frob D w) ^ (p^(t+1)))).Finite)
    (triv : Ambient.inertiaRegion (D.emb w) k ≤ φ.ker)
    (quiet : ∀ g ∈ Ambient.inertiaRegion (D.emb w) k, z g = 0) :
    ∃ y, ∀ g ∈ dec D w, z g = (Change.model A φ hc).boundary y g := by
  obtain ⟨m,y,kill,e⟩ := frob_solve A hc (frob D w) bound _ hx
  let ρ := Change.model A φ hc
  have hw : ρ.crossed (z - ρ.boundary y) := ρ.cycles.sub_mem hz (ρ.boundary_crossed y)
  have hi : Ambient.inertiaRegion (D.emb w) k ≤ zeroGroup hw := by
    rintro g hg
    have hq : Quiet A p g := by
      obtain ⟨u,hu,rfl⟩ := hg
      exact safe (D.emb w) ((Arch.group k).symm u) (by rwa [MulEquiv.apply_symm_apply])
    change z g - ρ.boundary y g = 0
    rw [quiet g hg,DiscreteAction.boundary,show ρ.act g y = y from
      good_fixed A hc hq (triv hg) kill,sub_self,sub_self]
  have hf : frob D w ∈ zeroGroup hw := sub_eq_zero.mpr e.symm
  exact ⟨y,fun g hg => sub_eq_zero.mp (full_dec _ (hw.1.isClosed_fiber 0) hi hf g hg)⟩

end QAInterp
#print axioms QAInterp.finite_twisted
#print axioms QAInterp.frob_solve
#print axioms QAInterp.unram_boundary
