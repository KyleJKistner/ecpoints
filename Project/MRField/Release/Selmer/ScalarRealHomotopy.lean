import MRField.Release.Selmer.ScalarRealH3

/-!
# Uniqueness of the compact trace up to R-linear homotopy

We retain degree four. The homotopy is defined on all degree-four
tables, and the homotopy identity holds on continuous cochains of
degree three. We first factor the discrepancy on continuous scalar
cochains through their outgoing differential, then extend this
factorization to the coefficient algebra. No splitting over a general
coefficient ring is postulated.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ScalarRealization.Compact
open Boundary Primitive Filter TraceExtension ContinuousFibre

variable {Γ S k R : Type*} [Group Γ] [Field k] [CommRing R]
    {N : Γ → Filter Γ} {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)}

/-- Pack global quadruples and local triples in one index. -/
abbrev Index4 (A : Sites Γ S) :=
  (Γ × Γ × Γ × Γ) ⊕ (Σ v, A.D v × A.D v × A.D v)

/-- In degree four the local term has sign res(c) − d₂(z). -/
def outgoing (A : Sites Γ S) (ξ : Γ →* R) : A.Top R →ₗ[R] (Index4 A → R) where
  toFun z := Sum.elim
    (fun x => d₃ ξ z.1 x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => z.1 (A.loc x.1 x.2.1) (A.loc x.1 x.2.2.1) (A.loc x.1 x.2.2.2) -
      d₂ (ξ.comp (A.loc x.1)) (z.2 x.1) x.2.1 x.2.2.1 x.2.2.2)
  map_add' x y := by
    funext i
    rcases i with ⟨g,h,i,j⟩ | ⟨v,g,h,i⟩
    · simp only [Sum.elim_inl,Sum.elim_inr,Prod.fst_add,map_add,Pi.add_apply]
    · simp only [Sum.elim_inl,Sum.elim_inr,Prod.fst_add,Prod.snd_add,Pi.add_apply,d₂,mul_add]
      abel
  map_smul' r x := by
    funext i
    rcases i with ⟨g,h,i,j⟩ | ⟨v,g,h,i⟩
    · simp only [Sum.elim_inl,Sum.elim_inr,Prod.smul_fst,map_smul,Pi.smul_apply,RingHom.id_apply]
    · simp only [Sum.elim_inl,Sum.elim_inr,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,d₂,smul_eq_mul,
        RingHom.id_apply,mul_add,mul_sub]
      rw [mul_left_comm]

/-- Continuous degree-three compact cochains without a cycle restriction. -/
def C (A : Sites Γ S) (R : Type*) [CommRing R] (N : Γ → Filter Γ)
    (O : ∀ v, A.D v → Filter (A.D v)) : Submodule R (A.Top R) where
  carrier := {z | LC₃ N z.1 ∧ ∀ v, LC₂ (O v) (z.2 v)}
  zero_mem' := ⟨(c3 R R N).zero_mem,fun v => (c2 R R (O v)).zero_mem⟩
  add_mem' := fun {_ _} x y => ⟨(c3 R R N).add_mem x.1 y.1,
    fun v => (c2 R R (O v)).add_mem (x.2 v) (y.2 v)⟩
  smul_mem' := fun r _ x => ⟨(c3 R R N).smul_mem r x.1,
    fun v => (c2 R R (O v)).smul_mem r (x.2 v)⟩

theorem closed_iff (ξ : Γ →* R) (z : A.Top R) :
    z ∈ Z A ξ N O ↔ z ∈ C A R N O ∧ outgoing A ξ z = 0 := by
  constructor
  · rintro ⟨hc,hl,hg,he⟩
    refine ⟨⟨hc,hl⟩,?_⟩
    funext x
    rcases x with ⟨g,h,i,j⟩ | ⟨v,g,h,i⟩
    · exact congrFun (congrFun (congrFun (congrFun hg g) h) i) j
    · exact sub_eq_zero.mpr (he v g h i).symm
  · rintro ⟨⟨hc,hl⟩,e⟩
    refine ⟨hc,hl,?_,?_⟩
    · funext g h i j
      exact congrFun e (.inl (g,h,i,j))
    · intro v g h i
      exact (sub_eq_zero.mp (congrFun e (.inr ⟨v,g,h,i⟩))).symm

variable [Algebra k R] {χ : Γ →* k}

private theorem outgoing_change (z : A.Top k) :
    outgoing A (twist R χ) (change A (algebraMap k R) z) =
      fun x => algebraMap k R (outgoing A χ z x) := by
  funext x
  rcases x with ⟨g,h,i,j⟩ | ⟨v,g,h,i⟩ <;>
    simp [outgoing,Sum.elim,d₃,change,d₂,twist]

private def restrictField (A : Sites Γ S) (k R : Type*) [Field k] [CommRing R]
    [Algebra k R] (N : Γ → Filter Γ) (O : ∀ v, A.D v → Filter (A.D v)) :
    C A k N O →ₗ[k] A.Top R where
  toFun z := change A (algebraMap k R) z.val
  map_add' x y := by
    apply Prod.ext
    · funext g h i; exact map_add (algebraMap k R) (x.val.1 g h i) (y.val.1 g h i)
    · funext v g h; exact map_add (algebraMap k R) (x.val.2 v g h) (y.val.2 v g h)
  map_smul' r x := by
    have e (z : k) : algebraMap k R (r • z) = r • algebraMap k R z := by
      rw [smul_eq_mul,map_mul,Algebra.smul_def]
    apply Prod.ext
    · funext g h i; exact e (x.val.1 g h i)
    · funext v g h; exact e (x.val.2 v g h)

private theorem read_mem (u : R →ₗ[k] k) {z : A.Top R} (hz : z ∈ C A R N O) :
    change A u z ∈ C A k N O := by
  constructor
  · intro g h i
    obtain ⟨P,hP,Q,hQ,U,hU,e⟩ := hz.1 g h i
    exact ⟨P,hP,Q,hQ,U,hU,fun x hx y hy t ht => congrArg u (e x hx y hy t ht)⟩
  · intro v g h
    obtain ⟨P,hP,Q,hQ,e⟩ := hz.2 v g h
    exact ⟨P,hP,Q,hQ,fun x hx y hy => congrArg u (e x hx y hy)⟩

variable [FiniteDimensional k R]

/-- Extend a scalar-input, algebra-valued linear map by extending
the finitely many scalar components of its output. -/
private theorem extend_map {X : Type*} (f : (X → k) →ₗ[k] R) :
    ∃ h : (X → R) →ₗ[R] R, ∀ x : X → k, h (fun i => algebraMap k R (x i)) = f x := by
  let e := Module.finBasis k R
  refine ⟨∑ i, e i • coeff R ((e.coord i).comp f),fun x => ?_⟩
  have eq : (fun i => algebraMap k R (x i)) = simple x (1 : R) := by
    funext i; simp [simple,Algebra.smul_def]
  rw [eq,LinearMap.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl ?_) (e.sum_repr (f x))
  intro i _
  rw [LinearMap.smul_apply,coeff_simple,LinearMap.comp_apply,smul_eq_mul,Algebra.smul_def,
    mul_one,mul_comm]
  exact (Algebra.smul_def _ _).symm

/-- Vanishing on compact cycles is equivalent to an R-linear homotopy
on the continuous subcomplex. The homotopy can be taken to act on
the whole table space in degree four. -/
theorem homotopic_iff (t u : A.Top R →ₗ[R] R) :
    (∃ H : (Index4 A → R) →ₗ[R] R,
      ∀ z ∈ C A R N O, t z - u z = H (outgoing A (twist R χ) z)) ↔
    ∀ z ∈ Z A (twist R χ) N O, t z = u z := by
  constructor
  · rintro ⟨H,hH⟩ z hz
    obtain ⟨hc,e⟩ := (closed_iff _ z).mp hz
    exact sub_eq_zero.mp ((hH z hc).trans (by rw [e,map_zero]))
  · intro agree
    let d := (outgoing A χ).comp (C A k N O).subtype
    let f := ((t - u).restrictScalars k).comp (restrictField A k R N O)
    have h : LinearMap.ker d ≤ LinearMap.ker f := by
      intro z hz
      change t (change A (algebraMap k R) z.val) - u (change A (algebraMap k R) z.val) = 0
      apply sub_eq_zero.mpr
      exact agree _ (extend_closed ((closed_iff χ z.val).mpr ⟨z.property,hz⟩))
    let g := (LinearMap.ker d).liftQ f h
    obtain ⟨p,hp⟩ := (g.comp d.quotKerEquivRange.symm.toLinearMap).exists_extend
    have he (z : C A k N O) : p (d z) = f z := by
      change (p ∘ₗ (LinearMap.range d).subtype) (d.rangeRestrict z) = _
      rw [hp,LinearMap.comp_apply,LinearEquiv.coe_coe]
      have e : d.quotKerEquivRange.symm (d.rangeRestrict z) = (LinearMap.ker d).mkQ z :=
        d.quotKerEquivRange.symm_apply_apply ((LinearMap.ker d).mkQ z)
      rw [e]
      rfl
    obtain ⟨H,hH⟩ := extend_map p
    refine ⟨H,fun z hz => ?_⟩
    change (t - u) z = (H.comp (outgoing A (twist R χ))) z
    rw [decompose (k := k) z,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul,LinearMap.comp_apply,outgoing_change,hH]
    exact congrArg ((Module.finBasis k R) i • ·)
      (he ⟨_,read_mem ((Module.finBasis k R).coord i) hz⟩).symm

/-- Uniqueness up to homotopy for the concrete trace constructed
from continuous scalar invariants and reciprocity. -/
theorem homotopy [Fintype S] (T : Data A χ N O)
    (van : Vanishing χ N)
    (cont : ∀ v g, Tendsto (A.loc v) (O v g) (N (A.loc v g)))
    {t : A.Top R →ₗ[R] R} (ht : Subcomplex.Descends A (twist R χ) t N O)
    (norm : ∀ w : ∀ v, cycles (χ.comp (A.loc v)) (O v),
      t (change A (algebraMap k R) (0,fun v => (w v).val)) =
        algebraMap k R (∑ v, T.inv v (w v).val)) :
    ∃ H : (Index4 A → R) →ₗ[R] R,
      ∀ z ∈ C A R N O, t z - T.trace R z = H (outgoing A (twist R χ) z) :=
  (homotopic_iff t (T.trace R)).mpr (fun _ hz => unique_trace T van cont ht norm hz)

#print axioms closed_iff
#print axioms homotopic_iff
#print axioms homotopy

end Selmer.ScalarRealization.Compact
