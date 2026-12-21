import Bridge.EulerPlane

/-!
# Local inertia commutators and open subgroups

An inertia commutator preserves the leading term of every nonzero
element of the algebraic closure of the p-adic field. Consequently at
odd p it fixes every element fixed by its square. Open subgroups may
be taken without a normality hypothesis.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace ECPoints.Local.Euler
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open Representation Function Module IntermediateField
open Selmer Selmer.Scalar ResidualImage

variable {p : ℕ} [Fact p.Prime]

def PreservesGrade (g : GQp p) : Prop :=
  ∀ x : Qpbar p, x ≠ 0 → ‖g x - x‖ < ‖x‖

theorem grade_ratio {a : GQp p} (ha : a ∈ inertia p) (b : GQp p)
    (x : Qpbar p) (hx : x ≠ 0) :
    ‖a (b x) - (b x / x) * a x‖ < ‖x‖ := by
  have hn : ‖b x / x‖ ≤ 1 := by
    rw [norm_div,norm_gqp_apply,div_self (norm_ne_zero_iff.mpr hx)]
  have hd := mem_inertia_iff_norm.mp ha (b x / x) hn
  have he : a (b x) - (b x / x) * a x = (a (b x / x) - b x / x) * a x := by
    rw [sub_mul,← map_mul,div_mul_cancel₀ _ hx]
  rw [he,norm_mul,norm_gqp_apply]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) hd

theorem inertia_grade {a b : GQp p} (ha : a ∈ inertia p) (hb : b ∈ inertia p)
    (x : Qpbar p) (hx : x ≠ 0) :
    ‖a (b x) - b (a x)‖ < ‖x‖ := by
  have h1 := grade_ratio ha b x hx
  have h2 := grade_ratio hb a x hx
  have he : a (b x) - b (a x) = (a (b x) - (b x / x) * a x) +
      -(b (a x) - (a x / x) * b x) := by ring
  rw [he]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
  rw [norm_neg]
  exact max_lt h1 h2

theorem inertia_comm_grade {a b : GQp p} (ha : a ∈ inertia p) (hb : b ∈ inertia p) :
    PreservesGrade (Scalar.comm a b) := by
  intro x hx
  obtain ⟨y,rfl⟩ := (b*a).surjective x
  have hy : y ≠ 0 := fun h => hx (h ▸ map_zero (b*a))
  have he : Scalar.comm a b * (b*a) = a*b := by
    rw [Scalar.comm,mul_assoc,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
  rw [← AlgEquiv.mul_apply,he,norm_gqp_apply,AlgEquiv.mul_apply,AlgEquiv.mul_apply]
  exact inertia_grade ha hb y hy

theorem norm_two_local (odd : Odd p) : ‖(2 : Qpbar p)‖ = 1 := by
  have h : ‖((2 : ℕ) : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (Nat.coprime_two_right.mpr odd)
  simpa only [Nat.cast_ofNat,map_ofNat] using (norm_algebraMap' (Qpbar p) _).trans h

theorem PreservesGrade.fixed_of_square {g : GQp p} (hg : PreservesGrade g)
    (odd : Odd p) (x : Qpbar p) (hx : g (g x) = x) : g x = x := by
  by_contra hn
  have h := hg (g x - x) (sub_ne_zero.mpr hn)
  have he : g (g x - x) - (g x - x) = -(2 * (g x - x)) := by
    rw [map_sub,hx]
    ring
  rw [he,norm_neg,norm_mul,norm_two_local odd,one_mul] at h
  exact lt_irrefl _ h


variable {G : Type} [Group G]

theorem grade_second (σ : G →* GQp p) (r i s j : G) :
    PreservesGrade (σ (Scalar.comm (Scalar.comm r i) (Scalar.comm s j))) := by
  have hi (x y : G) : σ (Scalar.comm x y) ∈ inertia p :=
    absDegree_eq_one.mp (fixes_abelian (comm_mem x y) ((absDegree p).comp σ))
  have hmap (x y : G) : σ (Scalar.comm x y) = Scalar.comm (σ x) (σ y) := by
    rw [Scalar.comm,Scalar.comm,map_mul,map_mul,map_mul,map_inv,map_inv]
  rw [hmap]
  exact inertia_comm_grade (hi _ _) (hi _ _)

variable [TopologicalSpace G] (b : FieldBase p p G)

theorem open_square (odd : Odd p) (H : Subgroup G) (ho : IsOpen (H : Set G))
    (g : G) (hg : PreservesGrade (b.σ g)) (h2 : g*g ∈ H) : g ∈ H := by
  let F := b.toBase.sub H ho
  have hs : b.σ g ∈ F.K.fixingSubgroup := by
    apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    intro x hx
    apply hg.fixed_of_square odd
    rw [← AlgEquiv.mul_apply,← map_mul]
    exact (F.mem_K x).mp hx ⟨g*g,h2⟩
  rw [F.fixing] at hs
  obtain ⟨u,hu⟩ := hs
  have he : u.val = g := b.op.injective hu
  exact he ▸ u.property

include b in
theorem second_square (odd : Odd p) (H : Subgroup G) (ho : IsOpen (H : Set G))
    (r i s j : G) :
    let g := Scalar.comm (Scalar.comm r i) (Scalar.comm s j)
    g*g ∈ H → g ∈ H :=
  open_square b odd H ho _ (grade_second b.σ r i s j)

#print axioms inertia_comm_grade
#print axioms PreservesGrade.fixed_of_square
#print axioms grade_second
#print axioms open_square
#print axioms second_square
end ECPoints.Local.Euler
