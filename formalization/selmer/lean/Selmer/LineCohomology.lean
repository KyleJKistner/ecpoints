import Selmer.LineTests
import Selmer.Primitive

/-!
# Cohomology of the two lines and the obstruction to a global lift

The global tables are ordinary continuous cohomology in degree one.
The class maps may be extended linearly off cycles. Only the values on
cycles are used. The middle space may be restricted to the inverse image
of the initial relaxed space. Its representatives are normalized by
subtracting a plane coboundary to fit the chosen quotient representatives.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Line
open Primitive Filter Module
open scoped Classical

variable {Γ k R L V S : Type*} [Group Γ] [Field k]
  [AddCommGroup R] [Module k R] [AddCommGroup L] [Module k L] [AddCommGroup V] [Module k V]
  {A : Plane Γ k} {N : Γ → Filter Γ}

def upper (a : Γ → k) (g : Γ) : k × k := (a g,0)

def lCycle (A : Plane Γ k) (a : Γ → k) : Prop :=
  ∀ g h, a (g*h) = a g + A.l g * a h

def vCycle (A : Plane Γ k) (y : Γ → k × k) : Prop :=
  ∀ g h, y (g*h) = y g + A.act g (y h)

theorem upper_closed {a : Γ → k} (ha : lCycle A a) : vCycle A (upper a) := by
  intro g h
  simp [upper,Plane.act,ha g h]

omit [Group Γ] in
theorem upper_lc {a : Γ → k} (ha : LC₁ N a) : LC₁ N (upper a) :=
  fun g => (ha g).mono fun _ e => Prod.ext e rfl

/-- The kernel, surjectivity and functoriality tests for class maps.
No exactness of the sequence on H¹ is included. -/
structure Global (X : Classes A R) (N : Γ → Filter Γ)
    (i : L →ₗ[k] V) (j : V →ₗ[k] R) where
  lcB : LC₁ N A.b
  lcX : ∀ r, LC₁ N (X.rep r)
  left : (Γ → k) →ₗ[k] L
  middle : (Γ → k × k) →ₗ[k] V
  ontoL : ∀ t, ∃ a, LC₁ N a ∧ lCycle A a ∧ left a = t
  ontoV : ∀ v, ∃ y, LC₁ N y ∧ vCycle A y ∧ middle y = v ∧ ∀ g, (y g).2 = X.rep (j v) g
  zeroL : ∀ a, LC₁ N a → lCycle A a → (left a = 0 ↔ ∃ w, ∀ g, a g = A.l g * w - w)
  zeroV : ∀ a, LC₁ N a → lCycle A a → (middle (upper a) = 0 ↔
    ∃ w, ∀ g, upper a g = A.act g w - w)
  inc : ∀ a, LC₁ N a → lCycle A a → i (left a) = middle (upper a)
  proj : ∀ y, LC₁ N y → vCycle A y → ∀ r, (∀ g, (y g).2 = X.rep r g) → j (middle y) = r

/-- The local class is in the ordinary image, before correcting to W. -/
def Liftable (A : Plane Γ k) (P : Places S Γ N) (x : Γ → k) : Prop :=
  ∀ v, ∃ y : P.D v → k × k, LC₁ (P.M v) y ∧
    (∀ g h, y (g*h) = y g + A.act (P.loc v g) (y h)) ∧
    ∃ w, ∀ g, x (P.loc v g) = (y g).2 + (A.m (P.loc v g) * w - w)

/-- Sign for the inhomogeneous differential d₁. -/
def obstruction (A : Plane Γ k) (x : Γ → k) (g h : Γ) := -(A.b g * x h)

theorem obstruction_closed {x : Γ → k} (hx : A.Closed x) :
    Boundary.d₂ A.l (obstruction A x) = 0 := by
  funext g h s
  simp only [Boundary.d₂,obstruction,A.mul,hx h s,Pi.zero_apply]
  ring

namespace Global
variable {X : Classes A R} {i : L →ₗ[k] V} {j : V →ₗ[k] R}
  (Y : Global X N i j)

include Y

theorem exact (v : V) : j v = 0 ↔ ∃ t, i t = v := by
  constructor
  · intro z
    obtain ⟨y,hy,cy,e,snd⟩ := Y.ontoV v
    let a := fun g => (y g).1
    have sy (g : Γ) : (y g).2 = 0 := by rw [snd,z,map_zero,Pi.zero_apply]
    have h : LC₁ N a := fun g => (hy g).mono fun _ eq => congrArg Prod.fst eq
    have c : lCycle A a := by
      intro g u
      simpa only [a,Plane.act,Prod.fst_add,sy,mul_zero,add_zero] using
        congrArg Prod.fst (cy g u)
    have eq : upper a = y := funext fun g => Prod.ext rfl (sy g).symm
    exact ⟨Y.left a,by rw [Y.inc _ h c,eq,e]⟩
  · rintro ⟨t,rfl⟩
    obtain ⟨a,ha,ca,rfl⟩ := Y.ontoL t
    rw [Y.inc _ ha ca]
    exact Y.proj _ (upper_lc ha) (upper_closed ca) 0 (fun g => by rw [map_zero]; rfl)

/-- The kernel consists of the connecting classes of quotient invariants. -/
theorem kernel (t : L) : i t = 0 ↔ ∃ s : k,
    (∀ g, A.m g * s = s) ∧ t = s • Y.left A.b := by
  constructor
  · intro ht
    obtain ⟨a,h,c,rfl⟩ := Y.ontoL t
    rw [Y.inc _ h c] at ht
    obtain ⟨w,hw⟩ := (Y.zeroV _ h c).mp ht
    have inv (g : Γ) : A.m g * w.2 = w.2 :=
      sub_eq_zero.mp (congrArg Prod.snd (hw g).symm)
    refine ⟨w.2,inv,?_⟩
    have e (g : Γ) : (a - w.2 • A.b) g = A.l g * w.1 - w.1 := by
      have eq : a g = A.l g * w.1 + A.b g * w.2 - w.1 := congrArg Prod.fst (hw g)
      rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,eq]
      ring
    have hc : LC₁ N (a - w.2 • A.b) := fun g =>
      ((h g).and (Y.lcB g)).mono fun _ q => congrArg₂ (· - ·) q.1 (congrArg (w.2 • ·) q.2)
    have cc : lCycle A (a - w.2 • A.b) := by
      intro g r
      rw [e,e,e,map_mul]
      ring
    have z := (Y.zeroL _ hc cc).mpr ⟨w.1,e⟩
    rw [map_sub,map_smul,sub_eq_zero] at z
    exact z
  · rintro ⟨s,inv,rfl⟩
    have c : lCycle A (s • A.b) := by
      intro g r
      simp only [Pi.smul_apply,smul_eq_mul,A.mul]
      linear_combination A.b g * inv r
    have h : LC₁ N (s • A.b) := fun g => (Y.lcB g).mono fun _ e => congrArg (s • ·) e
    rw [← map_smul,Y.inc _ h c]
    apply (Y.zeroV _ h c).mpr
    exact ⟨(0,s),fun g => Prod.ext (by simp [upper,Plane.act,mul_comm])
      (by simp [upper,Plane.act,inv])⟩

theorem kernel_dimension (ns : A.Nonsplit) :
    finrank k (LinearMap.ker i) = if ∀ g, A.m g = 1 then 1 else 0 := by
  split
  · rename_i tr
    have cy : lCycle A A.b := by intro g h; rw [A.mul,tr,mul_one,add_comm]
    have nz : Y.left A.b ≠ 0 := by
      intro h
      obtain ⟨w,hw⟩ := (Y.zeroL _ Y.lcB cy).mp h
      exact ns ⟨w,fun g => by rw [hw,tr,sub_mul,one_mul]⟩
    have ker : LinearMap.ker i = Submodule.span k {Y.left A.b} := by
      ext t
      rw [LinearMap.mem_ker,Y.kernel,Submodule.mem_span_singleton]
      exact ⟨fun ⟨s,_,e⟩ => ⟨s,e.symm⟩,fun ⟨s,e⟩ => ⟨s,by simp [tr],e.symm⟩⟩
    rw [ker,finrank_span_singleton nz]
  · rename_i nt
    suffices LinearMap.ker i = ⊥ by rw [this,finrank_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro t ht
    obtain ⟨s,inv,rfl⟩ := (Y.kernel t).mp ht
    have zs : s = 0 := by
      by_contra nz
      exact nt (fun g => mul_right_cancel₀ nz ((inv g).trans (one_mul _).symm))
    rw [zs,zero_smul]

/-- Resolve the obstruction in continuous H² by restricting the exact
two-cocycle. This applies only when M is trivial. -/
theorem lift (P : Places S Γ N) (inj : InjectiveH₂ P A.l) (tr : ∀ g, A.m g = 1)
    (r : R) (localLift : Liftable A P (X.rep r)) : ∃ v, j v = r := by
  have lc : LC₂ N (obstruction A (X.rep r)) := by
    intro g h
    refine ⟨_,Y.lcB g,_,Y.lcX r h,fun a ha b hb => ?_⟩
    exact congrArg Neg.neg (congrArg₂ (· * ·) ha hb)
  have vanish (s : S) : ∃ a : P.D s → k, LC₁ (P.M s) a ∧
      d₁ (A.l.comp (P.loc s)) a = fun g h => obstruction A (X.rep r) (P.loc s g) (P.loc s h) := by
    obtain ⟨y,hy,cy,w,e⟩ := localLift s
    refine ⟨fun g => (y g).1, fun g => (hy g).mono fun _ h => congrArg Prod.fst h,?_⟩
    funext g h
    simp only [d₁,MonoidHom.comp_apply,obstruction,e,tr,one_mul,sub_self,add_zero,cy,
      Prod.fst_add,Plane.act]
    ring
  obtain ⟨u,hu,du⟩ := inj _ lc (obstruction_closed (X.closed r)) vanish
  let y (g : Γ) := (u g,X.rep r g)
  have hy : LC₁ N y := fun g => ((hu g).and (Y.lcX r g)).mono fun _ e => Prod.ext e.1 e.2
  have cy : vCycle A y := by
    intro g h
    apply Prod.ext
    · have e := congrFun (congrFun du g) h
      simp only [d₁,obstruction] at e
      simp only [y,Prod.fst_add,Plane.act]
      linear_combination -e
    · exact X.closed r g h
  exact ⟨Y.middle y,Y.proj y hy cy r (fun _ => rfl)⟩

end Global
end Selmer.Line

#print axioms Selmer.Line.obstruction_closed
#print axioms Selmer.Line.Global.exact
#print axioms Selmer.Line.Global.kernel
#print axioms Selmer.Line.Global.kernel_dimension
#print axioms Selmer.Line.Global.lift
