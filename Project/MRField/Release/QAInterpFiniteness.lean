import MRField.Release.QAInterpDisks
import MRField.Release.QAInterpMetric
import MRField.Release.QAInterpUnram

/-! Finiteness of geometric p-primary points fixed by any positive
Frobenius power at almost every residue prime, uniformly in the place. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5000
namespace QAInterp
open MRField SAV SAV.Descent Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Local OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits
open scoped Classical

variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
  {r : Nat.Primes} {p q : ℕ} {g : GQp r.val}
  {e : Pad r} {ι : qbar →+* Qpbar r.val}

attribute [local instance] PV.cubeLaw

theorem finite_algebraicFixed (X : AV) [X.Standard] [X.Algebraic]
    (matchE : Ambient.Matches e ι)
    (hg : IsGeoFrob g q) (hq : 1 < q) (stable : X.Stable (Ambient.move e g))
    (unit : X.slack (.fin e) = 1) (away : ¬ r.val ∣ p) :
    (algebraicFixed X p (Ambient.move e g)).Finite := by
  let R := {u : Residue r | u^q = u}
  have : Finite R := (finite_digits_of_power _ hq).to_subtype
  let f (x : FixedUnit e (Ambient.move e g)) : R :=
    ⟨_,digit_fixed matchE hg x.val x.prop.1 x.prop.2⟩
  exact finite_of_disks X stable unit away f fun x y h =>
    digit_close matchE _ _ x.prop.1 y.prop.1 (congrArg (fun u : R => u.val) h)

section
variable [Algebra k ℂ] (i : AlgebraicClosure k →ₐ[k] ℂ)
  (X : AV) [X.Standard] (d : X.Defined (ground i)) (f : A.Point ℂ ≃+ X)
  (hf : ∀ a x, f ((SAV.Descent.action A i).act a x) = (X.auto d).act a (f x))

theorem coord_rational (x : Geom A) :
    (SAV.Descent.action A i).Defined alg (A.map i x) := by
  intro a ha
  have h : (gEquiv (SAV.Descent.base i) a).toAlgHom.comp i = i :=
    AlgHom.ext fun y => ha _ (Ambient.global_image i ⟨y,rfl⟩)
  change A.map (gEquiv (SAV.Descent.base i) a).toAlgHom (A.map i x) = _
  rw [← A.map_comp,h]

include hf in
theorem fixed_via (matchE : Ambient.Matches e ι) (hg : IsGeoFrob g q)
    (hq : 1 < q) (fix : Fixes (Ambient.move e g) (ground i))
    (unit : X.slack (.fin e) = 1) (away : ¬ r.val ∣ p) :
    (fixedPoints A p (cut i ⟨Ambient.move e g,fix⟩)).Finite := by
  have := d.algebraic
  let a : fixer (ground i) := ⟨Ambient.move e g,fix⟩
  let b := f.toAddMonoidHom.comp (A.map i)
  have inj : Function.Injective b := f.injective.comp (A.map_injective i)
  apply ((finite_algebraicFixed X matchE hg hq (d fix) unit away).preimage inj.injOn).subset
  rintro x ⟨⟨n,hn⟩,hx⟩
  refine ⟨(X.auto_defined_of_le d (le_alg _)).mp ((coord_rational A i x).map f hf),
    ⟨n,(map_nsmul b _ _).symm.trans (by rw [hn,map_zero])⟩,?_⟩
  change (X.auto d).act a (f (A.map i x)) = f (A.map i x)
  rw [← hf,← map_act,show A.act (cut i a) x = x from hx]
end

def FiniteFrob (p : ℕ) (r : Nat.Primes) :=
  ∀ (ι : qbar →+* Qpbar r.val) (n : ℕ), n ≠ 0 →
    (fixedPoints A p (((Arch.group k).symm (arithFrobAt (Arch.number k) ι)) ^ n)).Finite

theorem eventually_finiteFrob (p : ℕ) [hp : Fact p.Prime] :
    ∀ᶠ r in cofinite, FiniteFrob A p r := by
  let _ : Algebra k ℂ := Ambient.baseAlgebra k
  let _ := Models.standard
  let i := Ambient.embedding k
  obtain ⟨X,d,f,hf⟩ := SAV.Descent.model A (SAV.Descent.base i)
  obtain ⟨Y,_,d',f',hf'⟩ := (SAV.Descent.action A i).via_standard X d f hf
  have := d'.algebraic
  have away : ∀ᶠ r : Nat.Primes in cofinite, ¬r.val ∣ p := by
    apply eventually_cofinite.mpr
    simp only [not_not]
    exact ((Set.finite_Iic p).preimage (f := fun r : Nat.Primes => r.val)
      Subtype.val_injective.injOn).subset fun _ h => Nat.le_of_dvd hp.out.pos h
  filter_upwards [Y.slack.cofinite,away] with r unit prime
  intro ι n hn
  obtain ⟨e,he⟩ := Ambient.exists_match ι
  obtain ⟨u,hg,hu⟩ := (isGeoFrobK_iff ..).mp (arithFrobAt_spec (Arch.number k) ι)
  let v := u ^ n
  have hv : IsGeoFrob v.val (resCard (Arch.number k) ι ^ n) := hg.pow n
  have hq : 1 < resCard (Arch.number k) ι ^ n := one_lt_pow₀ (one_lt_resCard _ _) hn
  let a := Ambient.realized e ι k he v
  have hs := fixed_via A i Y d' f' hf' he hv hq
    (Ambient.match_ground e ι k he v) (unit e) prime
  change (fixedPoints A p (Ambient.restriction i e a)).Finite at hs
  have eq : Ambient.restriction i e a =
      (((Arch.group k).symm (arithFrobAt (Arch.number k) ι)) ^ n)⁻¹ := by
    rw [show Ambient.restriction i e a = Ambient.over ι k v from
      Ambient.restrict_match e ι k he v]
    simp only [Ambient.over,v,map_pow,hu,map_inv,inv_pow]
  rw [eq] at hs
  apply hs.subset
  rintro x ⟨hx,h⟩
  refine ⟨hx,?_⟩
  let a := (Arch.group k).symm (arithFrobAt (Arch.number k) ι) ^ n
  change (pointAction A k).act a⁻¹ x = x
  exact (congrArg ((pointAction A k).act a⁻¹) h.symm).trans (by
    rw [← end_mul,← map_mul,inv_mul_cancel,map_one]; rfl)

end QAInterp
#print axioms QAInterp.finite_algebraicFixed
#print axioms QAInterp.fixed_via
#print axioms QAInterp.eventually_finiteFrob
