import MRField.Release.QAInterpFirst
import MRField.SelmerFacts

/-! Compare the common residual group to one vertex Selmer group. Pay one
residual fibre per auxiliary evaluation. At the common places the required
local tests follow by conjugation and restriction of boundaries. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace QAInterp
open MRField MRField.Orbit SAV MRChecks.Power
open scoped Classical
variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
    {p t : ℕ} [hp : Fact p.Prime] {V : Type}
    (places : V → Set (GK k)) (ψ : V → GK k → Indices p t) (I : Set (GK k))
    (φ : GK k →* Indices p t) (hc : IsLocallyConstant φ)

def Covered {L : Type} [Field L] [Algebra k L] (f : Lift k k L) :=
  ∃ (v : V) (a : GK k), ∀ g, a * f.res g * a⁻¹ ∈ places v ∧
    ψ v (a * f.res g * a⁻¹) = φ (a * f.res g * a⁻¹)

theorem conjugate {G T : Type} [Group G] [TopologicalSpace G] [AddCommGroup T]
    (ρ : DiscreteAction G T) {z : G → T} (hz : ρ.crossed z) (a g : G) (y : T)
    (hy : z (a*g*a⁻¹) = ρ.boundary y (a*g*a⁻¹)) :
    z g = ρ.boundary (ρ.act a⁻¹ (y + z a)) g := by
  have e := hz.2 (a*g*a⁻¹) a
  rw [inv_mul_cancel_right,hz.2 a g,hy,DiscreteAction.boundary] at e
  calc
    z g = ρ.act a⁻¹ (ρ.act a (z g)) := by rw [← end_mul,← map_mul,inv_mul_cancel,map_one]; rfl
    _ = ρ.act a⁻¹ (ρ.act (a*g*a⁻¹) (y + z a) - (y + z a)) := by
      rw [map_add]
      congr 1
      symm
      apply sub_eq_iff_eq_add.mpr
      rw [add_comm (ρ.act a (z g)) (y + z a)]
      calc
        _ = (ρ.act (a*g*a⁻¹) y - y + ρ.act (a*g*a⁻¹) (z a)) + y := by abel
        _ = _ := by rw [← e]; abel
    _ = _ := by
      rw [map_sub,DiscreteAction.boundary,← end_mul,← map_mul,
        ← mul_assoc,inv_mul_cancel_left, map_mul]
      rfl

omit [NumberField k] in
theorem covered_test (hc : IsLocallyConstant φ) {L : Type} [Field L] [Algebra k L]
    (f : Lift k k L) (h : Covered places ψ φ f)
    {z : GK k → Change.fibre A p t k} (hz : z ∈ First A places ψ I φ hc) :
    z ∈ Change.test A φ hc f := by
  obtain ⟨v,a,ha⟩ := h
  obtain ⟨y,hy⟩ := hz.2.2.1 v
  let ρ := Change.model A φ hc
  let w := ρ.act a⁻¹ (y + z a)
  have hw (g : GK L) : z (f.res g) = ρ.boundary w (f.res g) := by
    apply conjugate ρ hz.1
    rw [hy _ (ha g).1,(ha g).2,scalar_smul]
    rfl
  refine ⟨Change.embed A p t f w,funext fun g => ?_⟩
  rw [← Change.map_boundary A f φ hc]
  exact congrArg (Change.embed A p t f) (hw g).symm

omit [NumberField k] in
theorem first_sub (hc : IsLocallyConstant φ) (x y : First A places ψ I φ hc) :
    x.val - y.val ∈ First A places ψ I φ hc := by
  refine ⟨(Change.model A φ hc).cycles.sub_mem x.prop.1 y.prop.1,?_,?_,?_⟩
  · intro g
    rw [Pi.sub_apply,map_sub,x.prop.2.1,y.prop.2.1,sub_zero]
  · intro v
    obtain ⟨u,hu⟩ := x.prop.2.2.1 v
    obtain ⟨w,hw⟩ := y.prop.2.2.1 v
    refine ⟨u-w,fun g hg => ?_⟩
    rw [Pi.sub_apply,hu g hg,hw g hg,map_sub,smul_sub]
    abel
  intro g hg
  rw [Pi.sub_apply,x.prop.2.2.2 g hg,y.prop.2.2.2 g hg,sub_zero]

variable {l d : ℕ} (σ : Fin l → GK k)

/-- Only the tests not accounted for by the common support. At a moving
prime one may use the vanishing on the auxiliary Frobenius and inertia. -/
def OtherTests (hc : IsLocallyConstant φ) :=
  ∀ z : First A places ψ I φ hc, (∀ j, z.val (σ j) = 0) →
    ∀ (J : Type) [Field J] [NumberField J] [Algebra k J] (f : Lift k k J) (v : Place J),
      ¬ Covered places ψ φ ((v.lift k).comp f) →
      z.val ∈ Change.test A φ hc ((v.lift k).comp f)

omit [NumberField k] in
theorem compare (hc : IsLocallyConstant φ) (h : OtherTests A places ψ I φ σ hc) :
    Nonempty (First A places ψ I φ hc ↪
      (Fin l → level (Change.D A p t k) 1) × Change.residual A φ hc) := by
  let X := First A places ψ I φ hc
  let val : X → Fin l → level (Change.D A p t k) 1 :=
    fun x i => ⟨x.val (σ i),by rw [level.mem,pow_one]; exact x.prop.2.1 _⟩
  let r (x : X) : X := Classical.choose (show ∃ y, val y = val x from ⟨x,rfl⟩)
  have hr (x : X) : val (r x) = val x := Classical.choose_spec
    (show ∃ y, val y = val x from ⟨x,rfl⟩)
  have same (x y : X) (he : val x = val y) : r x = r y := by
    unfold r
    congr 1
    exact funext fun a => propext (by rw [he])
  let diff (x : X) : X := ⟨_,first_sub A places ψ I φ hc x (r x)⟩
  have pass (x : X) : (diff x).val ∈ Change.allowed A φ hc := by
    refine ⟨(diff x).prop.1,fun J _ _ _ f v => ?_⟩
    by_cases hcov : Covered places ψ φ ((v.lift k).comp f)
    · exact covered_test A places ψ I φ hc _ hcov (diff x).prop
    apply h (diff x) _ J f v hcov
    intro i
    exact sub_eq_zero.mpr (congrArg Subtype.val (congrFun (hr x).symm i))
  let residual (x : X) : Change.residual A φ hc :=
    ⟨⟨_,pass x⟩,Subtype.ext (funext fun g => (diff x).prop.2.1 g)⟩
  refine ⟨⟨fun x => (val x,residual x),?_⟩⟩
  intro x y he
  have eq : x.val - (r x).val = y.val - (r y).val :=
    congrArg (fun z : Change.residual A φ hc => z.val.val) (congrArg Prod.snd he)
  rw [same x y (congrArg Prod.fst he)] at eq
  exact Subtype.ext (sub_left_inj.mp eq)

theorem size_list (hc : IsLocallyConstant φ) (h : OtherTests A places ψ I φ σ hc)
    (bound : Nat.card (MRField.killed p (Geom A)) ^ l * p ^ Change.dimension A φ hc ≤ 2^d) :
    ∃ list : Fin d → GK k, Detects (Coeff.pi p t) (actionOn A p t) (conditions A places ψ) I list := by
  have := Change.finite_ker A φ hc
  have hf : Finite (level (Change.D A p t k) 1) := finite_level p t A 1
  obtain ⟨f⟩ := compare A places ψ I φ σ hc h
  have := Finite.of_injective f f.injective
  apply finite_list A places ψ I φ hc
  refine (Nat.card_le_card_of_injective f f.injective).trans ?_
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,Change.size]
  have eq : Nat.card (level (Change.D A p t k) 1) = Nat.card (MRField.killed p (Geom A)) :=
    Nat.card_congr (Orbit.residual p t (Geom A)).toEquiv
  rwa [eq]

end QAInterp
#print axioms QAInterp.covered_test
#print axioms QAInterp.compare
#print axioms QAInterp.size_list
