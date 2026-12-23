import MRField.Release.Bridge.CyclicReciprocity

/-!
# The character product formula at prescribed finite places

For an odd prime and a matched test of order p, all infinite components
are trivial. Outside the prescribed places the local norm hypothesis
suffices. The finite sum in the formula uses ord modulo p.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

namespace ECPoints.Global.Cyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CFT
open Procyclic Selmer.Primitive Topology

attribute [local instance] reciprocity

variable {K : IntermediateField ℚ ℂ} [NumberField K] {ψ : Hecke K}
  {p : ℕ} [Fact p.Prime]

theorem infinite (odd : 2 < p) (hp : orderOf ψ = p)
    (v : NumberField.InfinitePlace K) (a : (Place.inf v).Completionˣ) :
    ψ.component (.inf v) a = 1 := by
  have h : ψ.parity v = 1 := by
    refine (ψ.parity_eq_or v).resolve_right fun hn => ?_
    have hh : ψ.parity v ^ orderOf ψ = 1 :=
      ψ.apply_pow_orderOf (Idele.single (.inf v) (-1))
    rw [hp,hn,((Fact.out : p.Prime).odd_of_ne_two (by omega)).neg_one_pow] at hh
    norm_num at hh
  rw [ψ.component_inf,h,ite_self]

theorem components {S : Set (FinPlace K)} [Fintype S] (odd : 2 < p)
    (hp : orderOf ψ = p) (x : Idele K)
    (outside : ∀ v ∉ S, ψ.component (.fin v) (x (.fin v)) = 1) :
    ∏ v : S, ψ.component (.fin v.val) (x (.fin v.val)) = ψ x := by
  classical
  let f : S → Place K := fun v => .fin v.val
  let g : Place K → qbar := fun v => ψ.component v (x v)
  have hin : Function.Injective f := fun _ _ h => Subtype.ext (Place.fin.inj h)
  have hs : Function.mulSupport g ⊆ ↑(Finset.univ.image f) := by
    rintro (v|v) hv
    · exact (hv (infinite odd hp _ _)).elim
    · by_cases h : v ∈ S
      · exact Finset.mem_image.mpr ⟨⟨v,h⟩,Finset.mem_univ _,rfl⟩
      exact (hv (outside _ h)).elim
  rw [← ψ.finprod_component x,finprod_eq_prod_of_mulSupport_subset g hs,Finset.prod_image hin.injOn]

variable {S : Set (FinPlace K)}
  (y : GK K →* Multiplicative (ZMod p)) (hy : LC₁ (𝓝) y)

/-- Every completion above a place in S sees the unramified degree character. -/
def Tests (S : Set (FinPlace K)) (y : GK K →* Multiplicative (ZMod p)) : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (ι : qbar →+* Qpbar q), finPlace K ι ∈ S →
    y.comp (resK K ι) = localDegreeMod K ι p

/-- Outside S an idèle must be locally a norm. -/
def Off (S : Set (FinPlace K)) (x : Idele K) : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (ι : qbar →+* Qpbar q), finPlace K ι ∉ S →
    x (.fin (finPlace K ι)) ∈
      (Place.normMap (FinPlace.over (comap_finPlace ι (galCharacter y hy).le_H))).range

theorem off_trivial (m : Match (galCharacter y hy) ψ) {x : Idele K}
    (off : Off y hy S x) (v : FinPlace K) (hv : v ∉ S) :
    ψ.component (.fin v) (x (.fin v)) = 1 := by
  have h := component_norm m (FinPlace.over (comap_finPlace (pointAt v)
    (galCharacter y hy).le_H)) (off _ _ (by simpa only [finPlace_pointAt] using hv))
  exact (congrArg (fun t => ψ.component (.fin t) (x (.fin t))) (finPlace_pointAt v).symm).trans h

theorem test_value (m : Match (galCharacter y hy) ψ)
    (test : Tests S y) (v : S) (a : (Place.fin v.val).Completionˣ) :
    ψ.component (.fin v.val) a = tateChar p (v.val.ord a : ZMod p) := by
  have h := degree_component y hy (pointAt v.val) m
    (test _ _ (by simpa only [finPlace_pointAt] using v.property))
  rw [finPlace_pointAt] at h
  exact h a

variable [Fintype S]

theorem product_formula (odd : 2 < p) (m : Match (galCharacter y hy) ψ)
    (sur : Function.Surjective y) (test : Tests S y) (x : Idele K) (off : Off y hy S x) :
    tateChar p (∑ v : S, (v.val.ord (x (.fin v.val)) : ZMod p)) = ψ x := by
  classical
  have hp : orderOf ψ = p := (m.order_eq counts.lo).symm.trans (galCharacter_order y hy sur)
  rw [← components odd hp x (off_trivial y hy m off)]
  induction (Finset.univ : Finset S) using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty,AddChar.map_zero_eq_one]
  | @insert v s hv ih =>
    rw [Finset.sum_insert hv,Finset.prod_insert hv,AddChar.map_add_eq_mul,ih,
      test_value y hy m test v]

theorem diagonal_sum (odd : 2 < p) (sur : Function.Surjective y)
    (test : Tests S y) (a : Kˣ) (off : Off y hy S (Idele.diag a)) :
    ∑ v : S, (v.val.ord ((Place.fin v.val).algebraUnits a) : ZMod p) = 0 := by
  let ξ := galCharacter y hy
  have h := product_formula y hy odd ξ.match_hecke sur test _ off
  apply injective_tateChar p
  rw [AddChar.map_zero_eq_one]
  exact h.trans (ξ.hecke.le_ker_diag ⟨a,rfl⟩)

open Filter

theorem prescribed_idele (b : S → ZMod p) :
    ∃ x : Idele K, (∀ v ∉ S, x (.fin v) = 1) ∧
      ∀ v : S, (v.val.ord (x (.fin v.val)) : ZMod p) = b v := by
  classical
  let u (v : FinPlace K) : (Place.fin v).Completionˣ :=
    if h : v ∈ S then v.uniformizer ^ (b ⟨v,h⟩).val else 1
  let x : ∀ w : Place K, w.Completionˣ
    | .inf _ => 1
    | .fin v => u v
  have ho (v : FinPlace K) (hv : v ∉ S) : x (.fin v) = 1 := dite_eq_right hv
  have hx : ∀ᶠ v in cofinite, x v ∈ v.subgroup := by
    rw [eventually_cofinite]
    refine ((Set.toFinite S).image Place.fin).subset ?_
    rintro (_|v) hv
    · exact (hv (Subgroup.one_mem _)).elim
    · refine ⟨v,?_,rfl⟩
      by_contra h
      exact hv (show x (.fin v) ∈ (Place.fin v).subgroup by rw [ho v h]; exact one_mem _)
  refine ⟨⟨x,hx⟩,ho,fun v => ?_⟩
  change (v.val.ord (u v.val) : ZMod p) = b v
  rw [show u v.val = _ from dite_eq_left v.property,v.val.ord_pow,v.val.ord_uniformizer,
    mul_one,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem prescribed_diagonal (odd : 2 < p) (sur : Function.Surjective y)
    (test : Tests S y) (b : S → ZMod p) (hb : ∑ v, b v = 0) :
    ∃ a : Kˣ, Off y hy S (Idele.diag a) ∧
      ∀ v : S, (v.val.ord ((Place.fin v.val).algebraUnits a) : ZMod p) = b v := by
  let ξ := galCharacter y hy
  obtain ⟨x,hx,hb'⟩ := prescribed_idele b
  have off : Off y hy S x := by
    intro q _ ι hi
    rw [hx _ hi]
    exact one_mem _
  have e := product_formula y hy odd ξ.match_hecke sur test x off
  simp only [hb',hb,AddChar.map_zero_eq_one] at e
  obtain ⟨a,ha⟩ := norm_witness ξ.match_hecke e.symm
  refine ⟨a,?_,fun v => ?_⟩
  · intro q _ ι hi
    have h := ha _ _ (FinPlace.over (comap_finPlace ι ξ.le_H))
    rw [hx _ hi,one_div] at h
    exact (Subgroup.inv_mem_iff _).mp h
  obtain ⟨w,hw⟩ := Place.comap_surjective (inc ξ.le_H) (.fin v.val)
  have h := component_norm ξ.match_hecke hw (ha _ _ hw)
  have hh := congrArg (fun z => z * ξ.hecke.component (.fin v.val)
    ((Place.fin v.val).algebraUnits a)) h
  rw [← map_mul,div_mul_cancel,one_mul,test_value y hy ξ.match_hecke test v,
    test_value y hy ξ.match_hecke test v,(injective_tateChar p).eq_iff,hb'] at hh
  exact hh.symm

end ECPoints.Global.Cyclic

#print axioms ECPoints.Global.Cyclic.diagonal_sum
#print axioms ECPoints.Global.Cyclic.prescribed_diagonal
