import Bridge.ProcyclicPowerEquiv

/-!
# Primitive geometric labels in multiplicative residue notation

The trace subgroup uses precisely the sums along one fibre modulo p^k.
The resulting identification works for any comparison of the two
algebraic closures, since the target character is abelian.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7200

namespace ECPoints.Global.RelativeVariety.Residues
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve
open ECPoints.RelativeTwist
open Function Filter Additive
open scoped Classical Topology ECPoints.Tate Fin.CommRing

variable (p : Nat.Primes) (k : ℕ)
local notation "F" => Fin (p.val ^ (k+1))
local notation "Z" => ZMod (p.val ^ (k+1))
local notation "G" => Multiplicative (Z)
local notation "B₀" => RelativeTwist.kernel (pow_succ p.val k)

def coord : (F) ≃+* Z := ZMod.finEquiv (p.val ^ (k+1))

theorem coord_nat (j : Fin p.val) :
    coord p k (kernelIndex (pow_succ p.val k) j).val = ((j.val * p.val ^ k : ℕ) : Z) := by
  rw [kernel_val,map_natCast,mul_comm (p.val ^ k) j.val]

def encode (α : Additive GQ →+ F) : GQ →* G :=
  AddMonoidHom.toMultiplicativeRight ((coord p k).toAddMonoidHom.comp α)

def decode (χ : GQ →* G) : Additive GQ →+ F :=
  (coord p k).symm.toAddMonoidHom.comp (MonoidHom.toAdditive χ)

theorem encode_decode (χ : GQ →* G) : encode p k (decode p k χ) = χ := by
  ext g
  apply Multiplicative.toAdd.injective
  exact (coord p k).apply_symm_apply _

theorem decode_encode (α : Additive GQ →+ F) : decode p k (encode p k α) = α :=
  AddMonoidHom.ext fun _ => (coord p k).symm_apply_apply _

theorem decode_lc (χ : GQ →* G) (lc : IsLocallyConstant χ) :
    _root_.Selmer.Primitive.LC₁ (𝓝) (fun g => decode p k χ (ofMul g)) :=
  fun g => ((IsLocallyConstant.iff_eventually_eq _).mp lc g).mono fun _ h =>
    congrArg (fun v : G => (coord p k).symm v.toAdd) h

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
  ∀ x, ∑ j : Fin p.val, f (x + (j.1 * p.val ^ k : ℕ)) = 0

lemma trace_fibre (f : (Z) → P) (i : F) :
    ∑ b : B₀, f (coord p k (i+b.val)) =
      ∑ j : Fin p.val, f (coord p k i + (j.1 * p.val ^ k : ℕ)) := by
  rw [← Equiv.sum_comp (kernelIndex (pow_succ p.val k))
    (fun b : B₀ => f (coord p k (i+b.val)))]
  simp only [map_add,coord_nat]

theorem trace_iff (f : (Z) → P) :
    traceCondition p k E f ↔ ∀ i : F, ∑ b : B₀, f (coord p k (i+b.val)) = 0 := by
  constructor
  · exact fun h i => (trace_fibre p k E f i).trans (h _)
  · intro h x
    obtain ⟨i,rfl⟩ := (coord p k).surjective x
    exact (trace_fibre p k E f i).symm.trans (h i)

variable {p k E} {α : Additive GQ →+ Fin (p.val ^ (k+1))} (D : Model E p k α)
local notation "A" => SAV.AbVar.Point (Model.variety D) (AlgebraicClosure ℚ)
local notation "e₀" => Curve.points E (AlgebraicClosure ℚ)

def label : (A) →+ ((Z) → P) :=
  AddMonoidHom.mk' (fun x i => (e₀).symm ((D.globalPoints x).val ((coord p k).symm i))) (by
    intro x y
    funext i
    rw [map_add]
    exact map_add _ _ _)

theorem label_at (x : A) (i : F) :
    (e₀) (label D x (coord p k i)) = (D.globalPoints x).val i := by
  change (e₀) ((e₀).symm ((D.globalPoints x).val ((coord p k).symm (coord p k i)))) = _
  exact ((e₀).apply_symm_apply _).trans
    (congrArg (D.globalPoints x).val ((coord p k).symm_apply_apply i))

theorem label_inj : Injective (label D) := by
  intro x y he
  apply D.globalPoints.injective
  refine Subtype.ext (funext fun i => ?_)
  rw [← label_at,he,label_at]

theorem label_trace (x : A) : traceCondition p k E (label D x) := by
  rw [trace_iff]
  intro i
  apply (e₀).injective
  rw [map_sum,map_zero]
  simp only [label_at]
  exact (D.globalPoints x).property i

theorem label_surj (f : (Z) → P) (h : traceCondition p k E f) : ∃ x, label D x = f := by
  let v : (F) → Tate.Geom E := fun i => (e₀) (f (coord p k i))
  have hv : v ∈ normZero (B₀) (Tate.Geom E) := by
    intro i
    have hv := congrArg (e₀) ((trace_iff p k E f).mp h i)
    rw [map_sum,map_zero] at hv
    exact hv
  obtain ⟨x,hx⟩ := D.globalPoints.surjective ⟨v,hv⟩
  refine ⟨x,funext fun i => ?_⟩
  obtain ⟨j,rfl⟩ := (coord p k).surjective i
  apply (e₀).injective
  rw [label_at,hx]

variable (H : AddSubgroup (ZMod (p.val ^ (k+1)) → (variety E).Point (AlgebraicClosure ℚ))) (hH : ∀ f, f ∈ H ↔ traceCondition p k E f)

def geom (hH : ∀ f, f ∈ H ↔ traceCondition p k E f) : (A) ≃+ H :=
  AddEquiv.ofBijective ((label D).codRestrict H fun x => (hH _).mpr (label_trace D x))
    ⟨fun _ _ h => label_inj D (congrArg Subtype.val h),fun f => by
      obtain ⟨x,hx⟩ := label_surj D f.val ((hH _).mp f.property)
      exact ⟨x,Subtype.ext hx⟩⟩

theorem geom_action (e : AlgebraicClosure ℚ ≃ₐ[ℚ] QB) (σ : SAV.GK ℚ) (x : A) (i : Z) :
    let σQB := (e.symm.trans σ).trans e
    (geom D H hH (D.variety.act σ x)).val i =
      (variety E).act σ ((geom D H hH x).val
        (i - Multiplicative.toAdd (encode p k α σQB))) := by
  let s : GQ := σ
  obtain ⟨j,rfl⟩ := (coord p k).surjective i
  change label D (D.variety.act σ x) (coord p k j) =
    (variety E).act σ (label D x (coord p k j - coord p k (α (ofMul ((e.symm.trans σ).trans e)))))
  rw [conjugate p k e σ α,← map_sub]
  apply (e₀).injective
  rw [label_at,Curve.points_act,label_at]
  have eq := congrArg (fun v : RelativeTwist.Tuples (B₀) (Tate.Geom E) => v.val j)
    (D.global_action s x)
  beta_reduce at eq
  rw [RelativeTwist.action_apply] at eq
  exact eq


theorem geom_decoded (χ : GQ →* G) (D : Model E p k (decode p k χ))
    (H : AddSubgroup ((Z) → P)) (hH : ∀ f, f ∈ H ↔ traceCondition p k E f)
    (e : AlgebraicClosure ℚ ≃ₐ[ℚ] QB) (σ : SAV.GK ℚ)
    (x : D.variety.Point (AlgebraicClosure ℚ)) (i : Z) :
    let σQB : GQ := (e.symm.trans σ).trans e
    (geom D H hH (D.variety.act σ x)).val i =
      (variety E).act σ ((geom D H hH x).val (i - Multiplicative.toAdd (χ σQB))) := by
  have h := geom_action D H hH e σ x i
  rw [encode_decode] at h
  exact h

end ECPoints.Global.RelativeVariety.Residues

#print axioms ECPoints.Global.RelativeVariety.Residues.trace_iff
#print axioms ECPoints.Global.RelativeVariety.Residues.geom
#print axioms ECPoints.Global.RelativeVariety.Residues.geom_action
#print axioms ECPoints.Global.RelativeVariety.Residues.geom_decoded
