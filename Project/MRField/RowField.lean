import MRField.RowSuccess
import MRChecks.FrobRecord

/-! # A finite normal quotient recording any prescribed pair of lists -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace MRField.Detection
open MRChecks MRChecks.ScalarRows MRChecks.EvaluationLists Module LinearMap
open scoped Classical
variable {G D I : Type} [Group G] [Group D] {p d : ℕ} [hp : Fact p.Prime]
    {φ : G →* D} {S Y : Space p φ}
variable (S Y : Space p φ) {J : Type} (x : I → S.E) (y : J → Y.E)

theorem zero_one (e : S.E) : S.x 1 e = 0 := by
  have h := S.cocycle 1 1 e
  rw [one_mul,S.fixed _ φ.ker.one_mem] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem zero_inv {g : G} {e : S.E} (h : S.x g e = 0) : S.x g⁻¹ e = 0 := by
  have a := S.cocycle g⁻¹ g e
  rw [inv_mul_cancel,zero_one,h,map_zero,add_zero] at a
  exact a.symm

def hidden : Subgroup G where
  carrier := {g | g ∈ φ.ker ∧ (∀ i, S.x g (x i) = 0) ∧ (∀ j, Y.x g (y j) = 0)}
  one_mem' := ⟨φ.ker.one_mem,fun i => zero_one S _,fun j => zero_one Y _⟩
  mul_mem' {g h} a b := ⟨φ.ker.mul_mem a.1 b.1,
    fun i => by rw [S.cocycle,a.2.1,b.2.1,map_zero,zero_add],
    fun j => by rw [Y.cocycle,a.2.2,b.2.2,map_zero,zero_add]⟩
  inv_mem' {g} a := ⟨φ.ker.inv_mem a.1,fun i => zero_inv S (a.2.1 i),
    fun j => zero_inv Y (a.2.2 j)⟩

instance normal : (hidden S Y x y).Normal where
  conj_mem n hn g := ⟨by simp [MonoidHom.mem_ker,MonoidHom.mem_ker.mp hn.1],
    fun i => by rw [ScalarRows.conjugate S hn.1,hn.2.1,map_zero],
    fun j => by rw [ScalarRows.conjugate Y hn.1,hn.2.2,map_zero]⟩

abbrev recordGroup := G ⧸ hidden S Y x y
abbrev recordMap := QuotientGroup.mk' (hidden S Y x y)
def base : recordGroup S Y x y →* D :=
  QuotientGroup.lift (hidden S Y x y) φ (fun _ h => h.1)

def record (g : G) : D × (I → S.H) × (J → Y.H) :=
  (φ g,fun i => S.x g (x i),fun j => Y.x g (y j))

theorem zero_iff (g t : G) (e : S.E) :
    S.x (g⁻¹*t) e = 0 ↔ S.x g e = S.x t e := by
  constructor
  · intro h
    have h₁ := S.cocycle g (g⁻¹ * t) e
    rw [mul_inv_cancel_left,h,map_zero,add_zero] at h₁
    exact h₁.symm
  intro h
  rw [S.cocycle,← h,← S.cocycle,inv_mul_cancel,zero_one]

theorem record_iff (g t : G) :
    recordMap S Y x y g = recordMap S Y x y t ↔ record S Y x y g = record S Y x y t := by
  change (QuotientGroup.mk g : recordGroup S Y x y) = QuotientGroup.mk t ↔ _
  rw [QuotientGroup.eq]
  change (_ ∈ φ.ker ∧ _ ∧ _) ↔ _
  simp only [record,Prod.mk.injEq,funext_iff,MonoidHom.mem_ker,map_mul,map_inv,
    inv_mul_eq_one,zero_iff]

end MRField.Detection
#print axioms MRField.Detection.record_iff
