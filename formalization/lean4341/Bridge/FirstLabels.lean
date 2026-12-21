import Bridge.FirstModel

/-!
# The first cyclic layer in multiplicative residue notation

The Galois action is independent of the comparison between the two
algebraic closures, because every target character is abelian.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge.First
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve Selmer Selmer.SwitchRing.Frame.Arithmetic
open ECPoints.Global.CyclotomicVariety
open Function Filter Additive
open scoped Classical Topology ECPoints.Tate Fin.CommRing

variable (p : Nat.Primes)
local notation "F" => Fin p.val
local notation "Z" => ZMod (p.val ^ (0+1))
local notation "G" => Multiplicative (Z)

def coord : (F) ≃+* Z :=
  (ZMod.finEquiv p).trans (ZMod.ringEquivCongr (pow_one p.val).symm)

theorem coord_nat (i : F) : coord p i = ((i.val * p.val ^ 0 : ℕ) : Z) := by
  rw [pow_zero,mul_one,← map_natCast (coord p)]
  exact congrArg _ (by rw [Fin.cast_val_eq_self])

def decode (χ : GQ →* G) : Additive GQ →+ F :=
  (coord p).symm.toAddMonoidHom.comp (MonoidHom.toAdditive χ)

theorem encode_decode (χ : GQ →* G) : PrimeSwitch.level p (decode p χ) = χ := by
  ext g
  apply Multiplicative.toAdd.injective
  exact (coord p).apply_symm_apply _

theorem decode_encode (α : Additive GQ →+ F) : decode p (PrimeSwitch.level p α) = α :=
  AddMonoidHom.ext fun _ => (coord p).symm_apply_apply _

theorem decode_lc (χ : GQ →* G) (lc : IsLocallyConstant χ) :
    Primitive.LC₁ (𝓝) (fun g => decode p χ (ofMul g)) :=
  fun g => ((IsLocallyConstant.iff_eventually_eq _).mp lc g).mono fun _ h =>
    congrArg (fun v : G => (coord p).symm v.toAdd) h

theorem conjugate (e : AlgebraicClosure ℚ ≃ₐ[ℚ] QB) (σ : SAV.GK ℚ)
    (α : Additive GQ →+ F) :
    α (ofMul ((e.symm.trans σ).trans e)) = α (ofMul σ) := by
  let g : GQ := e
  let s : GQ := σ
  change α (ofMul (g * s * g⁻¹)) = α (ofMul s)
  rw [ofMul_mul,ofMul_mul,ofMul_inv,map_add,map_add,map_neg]
  abel

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]
local notation "P" => SAV.AbVar.Point (variety E) (AlgebraicClosure ℚ)

def traceCondition (f : (Z) → P) : Prop :=
  ∀ x, ∑ j : Fin p.val, f (x + (j.1 * p.val ^ 0 : ℕ)) = 0

theorem trace_iff (f : (Z) → P) : traceCondition p E f ↔ ∑ i, f (coord p i) = 0 := by
  constructor
  · intro h
    simpa only [zero_add,← coord_nat] using h 0
  · intro h x
    simp only [← coord_nat]
    exact (Equiv.sum_comp ((coord p).toEquiv.trans (Equiv.addLeft x)) f).trans
      (((coord p).toEquiv.sum_comp f).symm.trans h)

variable {p E} {α : Additive GQ →+ Fin p.val} (D : Model E p α)
local notation "A" => SAV.AbVar.Point (Model.variety D) (AlgebraicClosure ℚ)
local notation "e₀" => Curve.points E (AlgebraicClosure ℚ)

def label : (A) →+ ((Z) → P) :=
  AddMonoidHom.mk' (fun x i => (e₀).symm ((D.globalPoints x).val ((coord p).symm i))) (by
    intro x y
    funext i
    rw [map_add]
    exact map_add _ _ _)

theorem label_at (x : A) (i : F) :
    (e₀) (label D x (coord p i)) = (D.globalPoints x).val i := by
  change (e₀) ((e₀).symm ((D.globalPoints x).val ((coord p).symm (coord p i)))) = _
  exact ((e₀).apply_symm_apply _).trans
    (congrArg (D.globalPoints x).val ((coord p).symm_apply_apply i))

theorem label_inj : Injective (label D) := by
  intro x y he
  apply D.globalPoints.injective
  refine Subtype.ext (funext fun i => ?_)
  rw [← label_at,he,label_at]

theorem label_trace (x : A) : traceCondition p E (label D x) := by
  rw [trace_iff]
  apply (e₀).injective
  rw [map_sum,map_zero]
  simp only [label_at]
  exact (D.globalPoints x).property

theorem label_surj (f : (Z) → P) (h : traceCondition p E f) : ∃ x, label D x = f := by
  let v : Fin p.val → Tate.Geom E := fun i => (e₀) (f (coord p i))
  have hv : ∑ i, v i = 0 := by
    have hv := congrArg (e₀) ((trace_iff p E f).mp h)
    rw [map_sum,map_zero] at hv
    exact hv
  obtain ⟨x,hx⟩ := D.globalPoints.surjective ⟨v,hv⟩
  refine ⟨x,funext fun i => ?_⟩
  obtain ⟨j,rfl⟩ := (coord p).surjective i
  apply (e₀).injective
  rw [label_at,hx]

variable (H : AddSubgroup (ZMod (p.val ^ (0+1)) → (variety E).Point (AlgebraicClosure ℚ))) (hH : ∀ f, f ∈ H ↔ traceCondition p E f)

def geom (hH : ∀ f, f ∈ H ↔ traceCondition p E f) : (A) ≃+ H :=
  AddEquiv.ofBijective ((label D).codRestrict H fun x => (hH _).mpr (label_trace D x))
    ⟨fun _ _ h => label_inj D (congrArg Subtype.val h),fun f => by
      obtain ⟨x,hx⟩ := label_surj D f.val ((hH _).mp f.property)
      exact ⟨x,Subtype.ext hx⟩⟩

theorem geom_action (e : AlgebraicClosure ℚ ≃ₐ[ℚ] QB) (σ : SAV.GK ℚ) (x : A) (i : Z) :
    let σQB := (e.symm.trans σ).trans e
    (geom D H hH (D.variety.act σ x)).val i =
      (variety E).act σ ((geom D H hH x).val
        (i - Multiplicative.toAdd (PrimeSwitch.level p α σQB))) := by
  let s : GQ := σ
  obtain ⟨j,rfl⟩ := (coord p).surjective i
  change label D (D.variety.act σ x) (coord p j) =
    (variety E).act σ (label D x (coord p j - coord p (α (ofMul ((e.symm.trans σ).trans e)))))
  rw [conjugate p e σ α,← map_sub]
  apply (e₀).injective
  rw [label_at,Curve.points_act,label_at]
  exact congrArg (fun v : Signed.absoluteTuples E p => v.val j) (D.global_action s x)

end ECPoints.Global.NorthBridge.First

#print axioms ECPoints.Global.NorthBridge.First.geom_action
