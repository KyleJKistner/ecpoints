import MRField.Release.Bridge.ProcyclicEmbeddings
import MRField.Release.Bridge.ProcyclicArchive

/-!
# A shifted table from a primitive on the kernel of a character

The source of the arrow g is i, and its target is i + y(g).
This order matters because it produces the cup with the untwisted
character in the second variable. No coset representatives need to
be normalized, and there is no carry convention.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ECPoints.Global.Procyclic.Relative
open Function Filter Selmer Selmer.Bar Selmer.Primitive
open scoped Topology

variable {G k : Type} [Group G] [CommRing k]

def index (y : G →* Multiplicative k) (g : G) : k := (y g).toAdd

@[simp] theorem index_one (y : G →* Multiplicative k) : index y 1 = 0 := by
  rw [index,map_one]
  rfl

theorem index_mul (y : G →* Multiplicative k) (g h : G) :
    index y (g*h) = index y g + index y h := by
  rw [index,map_mul]
  rfl

theorem index_surjective {y : G →* Multiplicative k} (hy : Surjective y) :
    Surjective (index y) := by
  intro i
  obtain ⟨g,hg⟩ := hy (Multiplicative.ofAdd i)
  exact ⟨g,congrArg Multiplicative.toAdd hg⟩

theorem in_kernel {y : G →* Multiplicative k} {g : G} : index y g = 0 ↔ g ∈ y.ker := by
  change (y g).toAdd = (1 : Multiplicative k).toAdd ↔ y g = 1
  exact Multiplicative.toAdd.injective.eq_iff

variable [TopologicalSpace G] [IsTopologicalGroup G]
  {y : G →* Multiplicative k} {χ : G →* k} {z : G → G → k}

/-- A primitive after replacing the coefficients by functions on the quotient. -/
structure Shifted (y : G →* Multiplicative k) (χ : G →* k) (z : G → G → k)
    (x : G → k → k) : Prop where
  lc : ∀ i, IsLocallyConstant (fun g => x g i)
  relation : ∀ g h i,
    χ g * x h i - x (g*h) i + x g (i + index y h) = z g h

/-- Choosing lifts over the quotient transports a kernel splitting to
all arrows of the action on the quotient. -/
theorem shifted_table (hy : LC₁ (𝓝) y) (sur : Surjective y)
    (C : Cycle (ArithInv.scalar χ) z)
    (split : SplitAt (ArithInv.scalar χ) z y.ker.subtype) :
    ∃ x, Shifted y χ z x := by
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := ⟨rfl⟩
  obtain ⟨s,hs,ps⟩ := (C.split_iff_lift y.ker.subtype continuous_subtype_val).mp split
  obtain ⟨r,hr⟩ := (index_surjective sur).hasRightInverse
  let t (i : k) := Crossed.mk C 0 (r i)
  let w (g : G) (i : k) : y.ker := ⟨(r (i + index y g))⁻¹ * g * r i,by
    apply in_kernel.mp
    have e (x : G) : index y x⁻¹ = -index y x := by
      rw [index,map_inv]
      rfl
    rw [index_mul,index_mul,e,hr,hr]
    abel⟩
  let lift (g : G) (i : k) := t (i + index y g) * s (w g i) * (t i)⁻¹
  have proj (g : G) (i : k) : Crossed.proj C (lift g i) = g := by
    dsimp only [lift,t]
    rw [map_mul,map_mul,map_inv,Crossed.proj_mk,Crossed.proj_mk,ps]
    change r (i + index y g) * ((r (i + index y g))⁻¹ * g * r i) * (r i)⁻¹ = g
    group
  have mul (g h : G) (i : k) : lift (g*h) i = lift g (i + index y h) * lift h i := by
    have sh : i + index y (g*h) = i + index y h + index y g := by
      rw [index_mul]
      abel
    have ww : w (g*h) i = w g (i + index y h) * w h i := by
      apply Subtype.ext
      dsimp only [w,Subgroup.coe_mul]
      rw [sh]
      group
    dsimp only [lift]
    rw [ww,map_mul,sh]
    group
  refine ⟨fun g i => -Crossed.fst C (lift g i),?_,?_⟩
  · intro i
    have hi : IsLocallyConstant (fun g => i + index y g) :=
      ((IsLocallyConstant.iff_eventually_eq _).mpr hy).comp (fun a => i + a.toAdd)
    have cw : Continuous (fun g => w g i) :=
      (((hi.comp r).continuous.inv.mul continuous_id).mul continuous_const).subtype_mk _
    have cl : Continuous (fun g => lift g i) :=
      ((hi.comp t).continuous.mul (hs.comp cw)).mul continuous_const
    exact (IsLocallyConstant.iff_continuous _).mpr
      (((Crossed.continuous_fst C).comp cl).neg)
  · intro g h i
    rw [mul,Crossed.fst_mul_proj C (lift g (i + index y h)) (lift h i),proj,proj]
    change χ g * (-Crossed.fst C (lift h i)) -
      -(Crossed.fst C (lift g (i + index y h)) + χ g * Crossed.fst C (lift h i) + z g h)
        + -Crossed.fst C (lift g (i + index y h)) = z g h
    rw [mul_neg]
    abel


/-- The same identity with zero right side. -/
structure ArrowCycle (y : G →* Multiplicative k) (χ : G →* k) (a : G → k → k) : Prop where
  lc : ∀ i, IsLocallyConstant (fun g => a g i)
  mul : ∀ g h i, a (g*h) i = χ g * a h i + a g (i + index y h)

def diff (x : G → k → k) (g : G) (i : k) := x g (i+1) - x g i

omit [IsTopologicalGroup G] in
theorem Shifted.diff_cycle {x : G → k → k} (X : Shifted y χ z x) :
    ArrowCycle y χ (diff x) := by
  refine ⟨fun i => (X.lc (i+1)).comp₂ (X.lc i) (· - ·),?_⟩
  intro g h i
  have aux (j : k) : x (g*h) j = χ g * x h j + x g (j + index y h) - z g h := by
    rw [← X.relation g h j]
    abel
  simp only [diff,aux,mul_sub,add_right_comm i 1 (index y h)]
  abel

section Modulus
variable {n : ℕ} [NeZero n]
local notation "A" => ZMod n

/-- Induction around the cyclic quotient. -/
theorem cyclic_induction {P : A → Prop} (base : P 0) (step : ∀ i, P i → P (i+1))
    (i : A) : P i := by
  have aux (m : ℕ) : P m := by
    induction m with
    | zero => simpa only [Nat.cast_zero] using base
    | succ m ih => rw [Nat.cast_succ]; exact step _ ih
  simpa only [ZMod.natCast_zmod_val] using aux i.val

omit [IsTopologicalGroup G] in
/-- If the difference of x is the sum of a constant and the difference
of a shifted one-cocycle, the constant cupped with y represents z. -/
theorem Shifted.solve {χ : G →* A} {y : G →* Multiplicative A} {z : G → G → A}
    {x a : G → A → A} (X : Shifted y χ z x) (R : ArrowCycle y χ a) (c : G → A)
    (e : ∀ g i, diff x g i - diff a g i = c g) :
    ∃ b : G → A, LC₁ (𝓝) b ∧ s1 χ b = fun g h => z g h - c g * index y h := by
  let t (g : G) (i : A) := x g i - a g i
  have lin (g : G) (i : A) : t g i = t g 0 + c g * i := by
    refine cyclic_induction (P := fun j => t g j = t g 0 + c g * j) (by simp) ?_ i
    intro j hj
    have q : t g (j+1) = t g j + c g := by
      rw [← e g j]
      simp only [diff,t]
      abel
    rw [q,hj,mul_add,mul_one,add_assoc]
  refine ⟨fun g => t g 0, (IsLocallyConstant.iff_eventually_eq _).mp
    ((X.lc 0).comp₂ (R.lc 0) (· - ·)),?_⟩
  funext g h
  have w := lin g (index y h)
  simp only [t] at w
  rw [s1,← X.relation g h 0, zero_add]
  simp only [t,R.mul,zero_add,mul_sub]
  rw [show x g (index y h) = x g 0 - a g 0 + c g * index y h + a g (index y h) from
    sub_eq_iff_eq_add.mp w]
  abel

end Modulus
end ECPoints.Global.Procyclic.Relative
#print axioms ECPoints.Global.Procyclic.Relative.shifted_table
#print axioms ECPoints.Global.Procyclic.Relative.Shifted.diff_cycle
#print axioms ECPoints.Global.Procyclic.Relative.Shifted.solve
