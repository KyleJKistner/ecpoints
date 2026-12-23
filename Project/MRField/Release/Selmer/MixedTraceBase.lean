import MRField.Release.Selmer.MixedTraceInjective
import MRField.Release.Selmer.ContinuousFibrePositive

/-!
# An integral compact trace from ordinary local invariants

The invariant maps are given only on continuous scalar two-cocycles.
They kill continuous boundaries and sum to zero on global restrictions.
The extension to raw tables and the global degree-three correction are
constructed here over any self-injective commutative ring.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.MixedTrace

open Boundary Primitive Filter ContinuousFibre

variable {R Γ S : Type*} [CommRing R] [Group Γ]

def differential (χ : Γ →* R) : (Γ → Γ → R) →ₗ[R] (Γ → Γ → Γ → R) where
  toFun := d₂ χ
  map_add' a b := by
    funext g h i
    simp only [d₂, Pi.add_apply, mul_add]
    abel
  map_smul' r a := by
    funext g h i
    simp only [d₂, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, mul_add]
    rw [mul_left_comm]

/-- The actual continuous scalar two-cocycles. -/
def cycles (χ : Γ →* R) (N : Γ → Filter Γ) :=
  c2 R R N ⊓ LinearMap.ker (differential χ)

variable {χ : Γ →* R} {N : Γ → Filter Γ}

theorem cob_mem (mul : MulCont N) (lc : LC₁ N χ) (b : Γ → R) (hb : LC₁ N b) :
    Bar.s1 χ b ∈ cycles χ N := by
  change LC₂ N _ ∧ d₂ χ (Bar.s1 χ b) = 0
  constructor
  · intro g h
    obtain ⟨P,hP,Q,hQ,e⟩ := mul g h _ (hb (g*h))
    refine ⟨_,inter_mem (inter_mem (lc g) (hb g)) hP,_,inter_mem (hb h) hQ,?_⟩
    intro x hx y hy
    have ex : χ x = χ g := hx.1.1
    have eb : b x = b g := hx.1.2
    have ey : b y = b h := hy.1
    have exy : b (x*y) = b (g*h) := e x hx.2 y hy.2
    rw [Bar.s1,Bar.s1,ex,eb,ey,exy]
  · funext g h i
    simp only [d₂,Bar.s1,map_mul,mul_assoc,Pi.zero_apply,mul_add,mul_sub]
    abel

theorem restrict_mem {D : Type*} [Group D] (π : D →* Γ) {O : D → Filter D}
    (cont : ∀ g, Tendsto π (O g) (N (π g))) (a : cycles χ N) :
    (fun g h => a.val (π g) (π h)) ∈ cycles (χ.comp π) O := by
  have h : LC₂ N a.val ∧ d₂ χ a.val = 0 := a.property
  constructor
  · intro g i
    obtain ⟨U,hU,V,hV,e⟩ := h.1 (π g) (π i)
    exact ⟨π ⁻¹' U,(cont g) hU,π ⁻¹' V,(cont i) hV,fun x hx y hy => e _ hx _ hy⟩
  · change d₂ (χ.comp π) _ = 0
    funext g i j
    simpa only [d₂,MonoidHom.comp_apply,map_mul,Pi.zero_apply] using
      congrFun (congrFun (congrFun h.2 (π g)) (π i)) (π j)

variable [Fintype S]

/-- Ordinary integral local H² invariants specified on representatives. -/
structure Data (A : Sites Γ S) (χ : Γ →* R) (N : Γ → Filter Γ)
    (O : ∀ v, A.D v → Filter (A.D v)) where
  mul : ∀ v, MulCont (O v)
  lc : ∀ v, LC₁ (O v) (χ.comp (A.loc v))
  cont : ∀ v g, Tendsto (A.loc v) (O v g) (N (A.loc v g))
  inv : ∀ v, cycles (χ.comp (A.loc v)) (O v) →ₗ[R] R
  boundary : ∀ v b (hb : LC₁ (O v) b), inv v ⟨Bar.s1 (χ.comp (A.loc v)) b,
    cob_mem (mul v) (lc v) b hb⟩ = 0
  reciprocity : ∀ a : cycles χ N,
    ∑ v, inv v ⟨A.restrict₂ a.val v, restrict_mem (A.loc v) (cont v) a⟩ = 0

namespace Data

variable {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)}
    (T : Data A χ N O) (h : SelfInjective R)

/-- Auxiliary unrestricted extensions of the given invariants. -/
def localForm (v : S) : (A.D v → A.D v → R) →ₗ[R] R := (h.extend (T.inv v)).choose

theorem localForm_eval (v : S) (z : cycles (χ.comp (A.loc v)) (O v)) :
    T.localForm h v z.val = T.inv v z :=
  LinearMap.congr_fun (h.extend (T.inv v)).choose_spec z

theorem localForm_boundary (v : S) (b : A.D v → R) (hb : LC₁ (O v) b) :
    T.localForm h v (Bar.s1 (χ.comp (A.loc v)) b) = 0 :=
  (T.localForm_eval h v ⟨_,cob_mem (T.mul v) (T.lc v) b hb⟩).trans (T.boundary v b hb)

def restricted : c2 R R N →ₗ[R] R where
  toFun a := ∑ v, T.localForm h v (A.restrict₂ a.val v)
  map_add' a b := by
    have e (v : S) : A.restrict₂ (a+b).val v =
        A.restrict₂ a.val v + A.restrict₂ b.val v := rfl
    simp only [e,map_add,Finset.sum_add_distrib]
  map_smul' r a := by
    have e (v : S) : A.restrict₂ (r • a).val v = r • A.restrict₂ a.val v := rfl
    simp only [e,map_smul,Finset.smul_sum,RingHom.id_apply]

include T h in
theorem correction_exists :
    ∃ t : (Γ → Γ → Γ → R) →ₗ[R] R, ∀ a, LC₂ N a →
      t (d₂ χ a) = ∑ v, T.localForm h v (A.restrict₂ a v) := by
  have kill (a : c2 R R N) (ha : d₂ χ a.val = 0) : T.restricted h a = 0 := by
    let z : cycles χ N := ⟨a.val,a.property,ha⟩
    refine Eq.trans (Finset.sum_congr rfl ?_) (T.reciprocity z)
    intro v _
    exact T.localForm_eval h v ⟨_, restrict_mem (A.loc v) (T.cont v) z⟩
  obtain ⟨t,ht⟩ := h.factor ((differential χ).comp (c2 R R N).subtype) (T.restricted h) kill
  exact ⟨t,fun a ha => ht ⟨a,ha⟩⟩

/-- Subtract the global correction from the sum of the local values. -/
def base : A.Top R →ₗ[R] R where
  toFun z := (∑ v, T.localForm h v (z.2 v)) - (T.correction_exists h).choose z.1
  map_add' a b := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,Finset.sum_add_distrib]
    abel
  map_smul' r a := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,Finset.smul_sum,
      RingHom.id_apply,smul_sub]

theorem base_descends : Subcomplex.Descends A χ (T.base h) N O := by
  intro a b ha hb
  change (∑ v, T.localForm h v (A.restrict₂ a v - Bar.s1 (χ.comp (A.loc v)) (b v))) -
    (T.correction_exists h).choose (d₂ χ a) = 0
  rw [(T.correction_exists h).choose_spec a ha]
  simp only [map_sub, T.localForm_boundary h _ _ (hb _), sub_zero, sub_self]

theorem base_local (z : A.Local R) :
    T.base h (0,z) = ∑ v, T.localForm h v (z v) := by
  simp [base]

theorem base_value [DecidableEq S] (v : S) (z : cycles (χ.comp (A.loc v)) (O v)) :
    T.base h (A.atPlace v z.val) = T.inv v z := by
  rw [Sites.atPlace,T.base_local,Finset.sum_eq_single v]
  · simp [T.localForm_eval]
  · intro w _ hw
    simp [hw]
  · simp

end Data
end Selmer.MixedTrace

#print axioms Selmer.MixedTrace.Data.base_descends
#print axioms Selmer.MixedTrace.Data.base_value
