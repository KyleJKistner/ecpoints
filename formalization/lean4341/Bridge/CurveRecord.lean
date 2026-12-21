import Bridge.CurveJoint
import Bridge.PairTests

/-!
# The finite quotient recording independent continuous E[p] cocycles

Record the residual action, an arbitrary abelian character and a tuple of
continuous cocycles. The recording quotient is defined even for dependent
classes. For independent classes its set of elements is in bijection with
the product of the *attained* joint image and the entire tuple space.
This is a bijection of sets, without an assertion of a direct product of groups.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace ECPoints.Curve.Record
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open scoped Topology Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
variable {A ι : Type*} [CommGroup A] (χ : GQ →* A)

abbrev Cycle := ↥(cycles (residual E p) (𝓝))

variable (z : ι → Cycle E p)

def classes (i : ι) : residualH1 E p :=
  (boundaries (residual E p) (𝓝)).mkQ (z i)

def values (g : GQ) (i : ι) : Leaf p := (z i).val g

theorem values_mul (g h : GQ) (i : ι) :
    values E p z (g*h) i = values E p z g i + residual E p g (values E p z h i) := by
  have he := congrFun (congrFun (show Bar.d1 (residual E p) (z i).val = 0
    from (z i).property.2) g) h
  change residual E p g ((z i).val h) - (z i).val (g*h) + (z i).val g = 0 at he
  rw [sub_add_eq_add_sub, sub_eq_zero, add_comm] at he
  exact he.symm

theorem values_one : values E p z 1 = 0 := by
  funext i
  have h := values_mul E p z 1 1 i
  rw [one_mul, map_one, Module.End.one_apply] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- Equality of the recorded data is a group congruence. -/
def relation : Con GQ where
  r g h := joint E p χ g = joint E p χ h ∧ values E p z g = values E p z h
  iseqv := ⟨fun _ => ⟨rfl,rfl⟩, fun e => ⟨e.1.symm,e.2.symm⟩,
    fun a b => ⟨a.1.trans b.1,a.2.trans b.2⟩⟩
  mul' := by
    rintro a b c d ⟨ha,xa⟩ ⟨hc,xc⟩
    have he : residual E p a = residual E p b := congrArg Units.val (congrArg Prod.fst ha)
    refine ⟨by rw [map_mul, map_mul, ha, hc], ?_⟩
    funext i
    rw [values_mul, values_mul, xa, xc, he]

abbrev Q := (relation E p χ z).Quotient

def π : GQ →* Q E p χ z := (relation E p χ z).mk'

theorem onto : Function.Surjective (π E p χ z) := Con.mk'_surjective

theorem eq_iff (g h : GQ) : π E p χ z g = π E p χ z h ↔
    joint E p χ g = joint E p χ h ∧ values E p z g = values E p z h :=
  (relation E p χ z).eq

def base : Q E p χ z →* (joint E p χ).range :=
  (relation E p χ z).lift (joint E p χ).rangeRestrict
    (fun _ _ h => Subtype.ext h.1)

def tuple (u : Q E p χ z) : ι → Leaf p :=
  Con.liftOn u (values E p z) (fun _ _ h => h.2)

def abelian : Q E p χ z →* A :=
  (relation E p χ z).lift χ (fun _ _ h => congrArg Prod.snd h.1)

theorem base_π (g : GQ) :
    base E p χ z (π E p χ z g) = (joint E p χ).rangeRestrict g := rfl

theorem tuple_π (g : GQ) : tuple E p χ z (π E p χ z g) = values E p z g := rfl

theorem abelian_π (g : GQ) : abelian E p χ z (π E p χ z g) = χ g := rfl

theorem injection : Function.Injective (fun u => (base E p χ z u, tuple E p χ z u)) := by
  intro a b h
  obtain ⟨g,rfl⟩ := onto E p χ z a
  obtain ⟨t,rfl⟩ := onto E p χ z b
  exact (eq_iff E p χ z g t).mpr
    ⟨congrArg Subtype.val (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩

variable [Fintype ι]

theorem tuple_card :
    Nat.card (ι → Leaf p) = p.val ^ (2 * Fintype.card ι) := by
  change Nat.card (ι → Fin 2 → ZMod p) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_mul,
    Nat.card_eq_fintype_card]

theorem units_finite : Finite (Module.End (ZMod p) (Leaf p))ˣ :=
  Finite.of_injective (fun T : (Module.End (ZMod p) (Leaf p))ˣ => (T.val : Leaf p → Leaf p))
    (fun _ _ h => Units.ext (LinearMap.ext (congrFun h)))

theorem finite [Finite A] : Finite (Q E p χ z) := by
  let _ := units_finite p
  exact Finite.of_injective _ (injection E p χ z)

theorem degree_le [Finite A] :
    Nat.card (Q E p χ z) ≤ Nat.card (joint E p χ).range * p.val ^ (2 * Fintype.card ι) := by
  let _ := units_finite p
  rw [← tuple_card, ← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ (injection E p χ z)

variable (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hz : LinearIndependent (ZMod p) (classes E p z))

include hp hi hz in
theorem surjection : Function.Surjective (fun u => (base E p χ z u, tuple E p χ z u)) := by
  rintro ⟨j,y⟩
  obtain ⟨g,hg⟩ := j.property
  obtain ⟨u,hu,ha,hx⟩ := joint_values E p hp hi χ (classes E p z) hz
    (y - values E p z g)
  have hv : values E p z u = y - values E p z g := funext hx
  have hj : joint E p χ u = 1 := Prod.ext (Units.ext hu) ha
  refine ⟨π E p χ z (u * g), Prod.ext (Subtype.ext ?_) ?_⟩
  · change joint E p χ (u*g) = j.val
    rw [map_mul, hj, one_mul, hg]
  · funext i
    change values E p z (u*g) i = y i
    rw [values_mul, hu, Module.End.one_apply, hv, Pi.sub_apply, sub_add_cancel]

/-- Forgetting the group law, the quotient is a product. -/
def equiv (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hz : LinearIndependent (ZMod p) (classes E p z)) :
    Q E p χ z ≃ (joint E p χ).range × (ι → Leaf p) :=
  Equiv.ofBijective _ ⟨injection E p χ z,surjection E p χ z hp hi hz⟩

include hp hi hz in
theorem degree :
    Nat.card (Q E p χ z) = Nat.card (joint E p χ).range * p.val ^ (2 * Fintype.card ι) := by
  rw [Nat.card_congr (equiv E p χ z hp hi hz), Nat.card_prod, tuple_card]

/-- The joint-image point is specified as an element of the actual range. -/
abbrev Fibre (j : (joint E p χ).range) := {u : Q E p χ z // base E p χ z u = j}

def fibreEquiv (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hz : LinearIndependent (ZMod p) (classes E p z)) (j : (joint E p χ).range) :
    Fibre E p χ z j ≃ (ι → Leaf p) :=
  Equiv.ofBijective (fun u => tuple E p χ z u.val) (by
    constructor
    · intro a b h
      exact Subtype.ext (injection E p χ z (Prod.ext (a.property.trans b.property.symm) h))
    · intro y
      obtain ⟨u,hu⟩ := surjection E p χ z hp hi hz (j,y)
      exact ⟨⟨u, (Prod.mk.inj hu).1⟩, (Prod.mk.inj hu).2⟩)

include hp hi hz in
theorem fibre_card (j : (joint E p χ).range) :
    Nat.card (Fibre E p χ z j) = p.val ^ (2 * Fintype.card ι) := by
  rw [Nat.card_congr (fibreEquiv E p χ z hp hi hz j), tuple_card]

/-- Residual image over the field cut out by the abelian data. -/
abbrev restricted := (residual E p).asGroupHom.comp χ.ker.subtype

omit [Fintype ι] in
theorem base_snd (u : Q E p χ z) : (base E p χ z u).val.2 = abelian E p χ z u := by
  obtain ⟨g,rfl⟩ := onto E p χ z u
  rfl

omit [Fintype ι] in
theorem abelian_range : (abelian E p χ z).range = χ.range := by
  ext a
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨g,rfl⟩ := onto E p χ z u
    exact ⟨g,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨π E p χ z g,rfl⟩

/-- Restricting to the kernel of the abelian projection leaves only the
attained residual matrices over that kernel. -/
def relative (u : (abelian E p χ z).ker) : (restricted E p χ).range × (ι → Leaf p) :=
  (⟨(base E p χ z u.val).val.1, by
      obtain ⟨g,hg⟩ := (base E p χ z u.val).property
      have hχ : χ g = 1 := (congrArg Prod.snd hg).trans
        ((base_snd E p χ z u.val).trans (MonoidHom.mem_ker.mp u.property))
      exact ⟨⟨g,MonoidHom.mem_ker.mpr hχ⟩,congrArg Prod.fst hg⟩⟩,
    tuple E p χ z u.val)

omit [Fintype ι] in
theorem relative_injective : Function.Injective (relative E p χ z) := by
  intro u v h
  have ht (w : (abelian E p χ z).ker) : (base E p χ z w.val).val.2 = 1 :=
    (base_snd E p χ z w.val).trans (MonoidHom.mem_ker.mp w.property)
  refine Subtype.ext (injection E p χ z (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_))
  · exact congrArg Subtype.val (congrArg Prod.fst h)
  · exact (ht u).trans (ht v).symm
  · change tuple E p χ z u.val = tuple E p χ z v.val
    exact congrArg Prod.snd h

include hp hi hz in
theorem relative_surjective : Function.Surjective (relative E p χ z) := by
  rintro ⟨t,y⟩
  obtain ⟨g,hg⟩ := t.property
  obtain ⟨u,hu⟩ := surjection E p χ z hp hi hz ((joint E p χ).rangeRestrict g.val, y)
  have hb : (base E p χ z u).val = joint E p χ g.val := congrArg Subtype.val (Prod.mk.inj hu).1
  have ha : u ∈ (abelian E p χ z).ker := by
    rw [MonoidHom.mem_ker, ← base_snd, hb]
    exact MonoidHom.mem_ker.mp g.property
  exact ⟨⟨u,ha⟩,Prod.ext (Subtype.ext ((congrArg Prod.fst hb).trans hg)) (Prod.mk.inj hu).2⟩

include hp hi hz in
theorem relative_degree :
    Nat.card (abelian E p χ z).ker =
      Nat.card (restricted E p χ).range * p.val ^ (2 * Fintype.card ι) := by
  let e := Equiv.ofBijective (relative E p χ z)
    ⟨relative_injective E p χ z,relative_surjective E p χ z hp hi hz⟩
  rw [Nat.card_congr e, Nat.card_prod, tuple_card]

theorem relative_degree_le :
    Nat.card (abelian E p χ z).ker ≤
      Nat.card (residual E p).asGroupHom.range * p.val ^ (2 * Fintype.card ι) := by
  let _ := units_finite p
  have h : (restricted E p χ).range ≤ (residual E p).asGroupHom.range := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g.val,rfl⟩
  have h₁ := Nat.card_le_card_of_injective _ (relative_injective E p χ z)
  rw [Nat.card_prod,tuple_card] at h₁
  exact h₁.trans (Nat.mul_le_mul_right _ (Subgroup.card_le_of_le h))

include hp hi hz in
theorem absolute_degree :
    Nat.card (Q E p χ z) = Nat.card χ.range *
      (Nat.card (restricted E p χ).range * p.val ^ (2 * Fintype.card ι)) := by
  rw [← (abelian E p χ z).ker.card_mul_index, Subgroup.index_ker,
    abelian_range, relative_degree E p χ z hp hi hz, mul_comm]

variable (j : (joint E p χ).range)

omit [Fintype ι] in
theorem fibre_injective :
    Function.Injective (fun u : Fibre E p χ z j => tuple E p χ z u.val) :=
  fun a b h => Subtype.ext (injection E p χ z (Prod.ext (a.property.trans b.property.symm) h))

/-- Even an infinite abelian factor leaves finite fibres over every
attainable joint-image point. -/
scoped instance fibreFintype : Fintype (Fibre E p χ z j) :=
  Fintype.ofInjective _ (fibre_injective E p χ z j)

include hp hi hz in
theorem uniform (f : (ι → Leaf p) → ℚ) :
    PairRank.avg (fun u : Fibre E p χ z j => f (tuple E p χ z u.val)) =
      PairRank.avg f := by
  let e := fibreEquiv E p χ z hp hi hz j
  unfold PairRank.avg
  rw [Fintype.card_congr e, ← Equiv.sum_comp e f]
  rfl

include hp hi hz in
theorem zero_probability :
    PairRank.avg (fun u : Fibre E p χ z j =>
      if tuple E p χ z u.val = 0 then 1 else 0) =
      1 / (p.val : ℚ) ^ (2 * Fintype.card ι) := by
  let f (v : ι → Leaf p) : ℚ := if v = 0 then 1 else 0
  rw [uniform E p χ z hp hi hz j f]
  have h : PairRank.avg f = 1 / (Fintype.card (ι → Leaf p) : ℚ) :=
    PairRank.uniform_zero (LinearMap.id : Module.End (ZMod p) (ι → Leaf p))
      Function.surjective_id
  rw [h, ← Nat.card_eq_fintype_card, tuple_card, Nat.cast_pow]

include hp hi hz in
theorem one_zero_probability (hm : Fintype.card ι = 1) :
    PairRank.avg (fun u : Fibre E p χ z j =>
      if tuple E p χ z u.val = 0 then 1 else 0) = 1 / (p.val : ℚ) ^ 2 := by
  rw [zero_probability E p χ z hp hi hz j, hm, mul_one]

include hp hi hz in
theorem two_zero_probability (hm : Fintype.card ι = 2) :
    PairRank.avg (fun u : Fibre E p χ z j =>
      if tuple E p χ z u.val = 0 then 1 else 0) = 1 / (p.val : ℚ) ^ 4 := by
  rw [zero_probability E p χ z hp hi hz j, hm]

/-- The tuple in any plane coordinates. -/
def coordinates (b : Coordinates p) (u : Fibre E p χ z j) (i : ι) : ZMod p × ZMod p :=
  b (tuple E p χ z u.val i)

include hp hi hz in
theorem uniform_plane (b : Coordinates p) (f : (ι → ZMod p × ZMod p) → ℚ) :
    PairRank.avg (fun u => f (coordinates E p χ z j b u)) = PairRank.avg f := by
  let e := (fibreEquiv E p χ z hp hi hz j).trans
    (Equiv.arrowCongr (Equiv.refl ι) b.toEquiv)
  unfold PairRank.avg
  rw [Fintype.card_congr e, ← Equiv.sum_comp e f]
  rfl

include hp hi hz in
theorem single_average (b : Coordinates p) {x : ι → ZMod p} (hx : x ≠ 0) :
    PairRank.avg (fun u => PairRank.hit x (coordinates E p χ z j b u)) =
      1 / (p.val : ℚ)^2 := by
  rw [uniform_plane E p χ z hp hi hz j b (PairRank.hit x), PairRank.single_average hx,
    ZMod.card]

include hp hi hz in
theorem pair_average (b : Coordinates p) {x y : ι → ZMod p}
    (hx : x ≠ 0) (hy : ∀ a : ZMod p, y ≠ a • x) :
    PairRank.avg (fun u => PairRank.hit x (coordinates E p χ z j b u) *
      PairRank.hit y (coordinates E p χ z j b u)) = 1 / (p.val : ℚ)^4 := by
  rw [uniform_plane E p χ z hp hi hz j b (fun M => PairRank.hit x M * PairRank.hit y M),
    PairRank.pair_average hx hy, ZMod.card]

/-- The counting measure on each fibre gives the exact hypothesis of
the rank test with zero discrepancy. This is a finite average. -/
theorem counting_tests (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hz : LinearIndependent (ZMod p) (classes E p z)) (b : Coordinates p) :
    PairRank.Tests (fun _ : Fibre E p χ z j => (Fintype.card (Fibre E p χ z j) : ℚ)⁻¹)
      (coordinates E p χ z j b) 0 := by
  let Ω := Fibre E p χ z j
  have weight (f : Ω → ℚ) :
      ∑ u, (Fintype.card Ω : ℚ)⁻¹ * f u = PairRank.avg f := by
    rw [← Finset.mul_sum,PairRank.avg,div_eq_mul_inv,mul_comm]
  have hn : Nonempty Ω := ⟨(fibreEquiv E p χ z hp hi hz j).symm 0⟩
  refine ⟨le_rfl,?_,?_,?_⟩
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀]
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  · intro x hx
    rw [weight, single_average E p χ z hp hi hz j b hx, ZMod.card, sub_self, abs_zero]
  · intro x y hx hy
    rw [weight, pair_average E p χ z hp hi hz j b hx hy, ZMod.card, sub_self, abs_zero]

omit [Fintype ι] in
/-- On a fibre of residual identity the tuple computes the actual class
evaluations, independently of the chosen cocycle representatives. -/
theorem identity_eval (hj : j.val.1 = 1) (u : Fibre E p χ z j)
    (g : GQ) (hg : π E p χ z g = u.val) :
    ∃ h : residual E p g = 1, ∀ i,
      residualEval E p g h (classes E p z i) = tuple E p χ z u.val i := by
  have hb : joint E p χ g = j.val := congrArg Subtype.val
    ((base_π E p χ z g).symm.trans ((congrArg (base E p χ z) hg).trans u.property))
  refine ⟨congrArg Units.val ((congrArg Prod.fst hb).trans hj), fun i => ?_⟩
  rw [← hg]
  rfl

omit [Fintype ι] in
theorem values_conj (g s : GQ) (hg : residual E p g = 1) (i : ι) :
    values E p z (s * g * s⁻¹) i = residual E p s (values E p z g i) := by
  have he : residual E p (s * g * s⁻¹) = 1 := by
    rw [map_mul, map_mul, hg, mul_one, ← map_mul, mul_inv_cancel, map_one]
  have h := values_mul E p z (s * g * s⁻¹) s i
  rw [inv_mul_cancel_right, values_mul, he, Module.End.one_apply, add_comm] at h
  exact add_right_cancel h.symm

omit [Fintype ι] in
/-- At residual identity the zero event and its conditioning fibre are
conjugation invariant, as required for counting Frobenius classes. -/
theorem identity_conj (u s : Q E p χ z) (hu : (base E p χ z u).val.1 = 1) :
    base E p χ z (s * u * s⁻¹) = base E p χ z u ∧
    (tuple E p χ z (s * u * s⁻¹) = 0 ↔ tuple E p χ z u = 0) := by
  obtain ⟨g,rfl⟩ := onto E p χ z u
  obtain ⟨t,rfl⟩ := onto E p χ z s
  have ht : (residual E p).asGroupHom g = 1 := hu
  have hg : residual E p g = 1 := congrArg Units.val ht
  rw [← map_inv, ← map_mul, ← map_mul]
  constructor
  · apply Subtype.ext
    change joint E p χ (t * g * t⁻¹) = joint E p χ g
    apply Prod.ext
    · change (residual E p).asGroupHom (t * g * t⁻¹) = (residual E p).asGroupHom g
      rw [map_mul, map_mul, ht, mul_one, map_inv, mul_inv_cancel]
    · change χ (t * g * t⁻¹) = χ g
      rw [map_mul, map_mul, map_inv, mul_comm (χ t), mul_assoc, mul_inv_cancel, mul_one]
  · rw [tuple_π,tuple_π, funext_iff, funext_iff]
    apply forall_congr'
    intro i
    change values E p z (t*g*t⁻¹) i = 0 ↔ values E p z g i = 0
    rw [values_conj E p z g t hg]
    constructor
    · intro h
      have he := congrArg (residual E p t⁻¹) h
      rwa [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_apply] at he
    · intro h
      rw [h, map_zero]

end ECPoints.Curve.Record

#print axioms ECPoints.Curve.Record.finite
#print axioms ECPoints.Curve.Record.degree
#print axioms ECPoints.Curve.Record.relative_degree_le
#print axioms ECPoints.Curve.Record.relative_degree
#print axioms ECPoints.Curve.Record.absolute_degree
#print axioms ECPoints.Curve.Record.uniform
#print axioms ECPoints.Curve.Record.one_zero_probability
#print axioms ECPoints.Curve.Record.two_zero_probability
#print axioms ECPoints.Curve.Record.counting_tests
#print axioms ECPoints.Curve.Record.identity_eval
#print axioms ECPoints.Curve.Record.identity_conj
