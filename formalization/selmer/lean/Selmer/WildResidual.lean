import Selmer.WildKummer

/-!
# Residual tests for geometric Kummer equality

The positive complexes are constructed directly from the reduction
kernel. A rational point has a residual Kummer cocycle. Two such classes
coincide only when the difference of the points has a rational division.
Thus a bound on residual positive H¹ and enough point cosets suffice to
identify the geometric and ordinary groups, without infinite corank data.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.Wild
open Filter Primitive Bar ContinuousFibre FibreSubgroup

variable {G R D A : Type*} [Group G] [CommRing R] [AddCommGroup D] [Module R D]
  [AddCommGroup A] {J : G →* Module.End R D} {M : G →* AddMonoid.End A}
  {N : G → Filter G} {π : R} {E : Embedding J M} {W : Submodule R D}
  {B : Type*} [AddCommGroup B] {H : Subgroup G} {F : Division π N E}
  {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V] {r : R}
  {f : R →+* S} {L : G →* Module.End S V}

/-- Pull back the formal subgroup on points. Surjectivity of the scalar
map makes the pullback linear over the finite coefficient ring. -/
def line (X : GlobalTorsion.Sequence f r L J) (q : Function.Surjective f)
    (W : Submodule R D) : Submodule S V where
  carrier := {x | X.i x ∈ W}
  zero_mem' := by change X.i 0 ∈ W; rw [map_zero]; exact W.zero_mem
  add_mem' := by
    intro x y hx hy
    change X.i (x+y) ∈ W
    rw [map_add]
    exact W.add_mem hx hy
  smul_mem' := by
    intro s x hx
    obtain ⟨a,rfl⟩ := q s
    change X.i (f a • x) ∈ W
    rw [X.scalar]
    exact W.smul_mem a hx

namespace Reduction
variable (C : Reduction F H B W) (X : GlobalTorsion.Sequence f r L J)
  (q : Function.Surjective f)

include C in
theorem line_stable (g : G) (x : V) (hx : x ∈ line X q W) : L g x ∈ line X q W := by
  change X.i (L g x) ∈ W
  rw [X.equivariant]
  exact C.stable g _ hx

include X F in
theorem finite_action [Finite V] : LC₁ N L := by
  intro g
  classical
  letI : Fintype V := Fintype.ofFinite V
  have aux (s : Finset V) : ∀ᶠ h in N g, ∀ x ∈ s, J h (X.i x) = J g (X.i x) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s _ ih =>
      exact ((F.orbits (X.i x) g).and ih).mono fun h e => by simpa using e
  have h : ∀ᶠ h in N g, ∀ x, J h (X.i x) = J g (X.i x) := by
    simpa using aux Finset.univ
  exact h.mono fun h e => LinearMap.ext fun x =>
    X.injective (by rw [X.equivariant,X.equivariant,e])

/-- The ordinary positive complex at any finite level. -/
def positive [Finite V] (mul : MulCont N) : Positive L N :=
  Positive.ordinary mul (finite_action (F := F) X) (line X q W) (C.line_stable X q)

include C in
theorem fixed_full (x : D) (hx : ∀ g, J g x - x ∈ W) : x ∈ W :=
  C.no_invariants x fun h => hx h.val

/-- Purely ordinary control before identifying the infinite geometric group. -/
theorem control [Finite V] (mul : MulCont N) (divide : ∀ x : D, ∃ y, π • y = x)
    (power : ∃ n : ℕ, r = π ^ n) :
    Ordinary X (C.positive X q mul) (ordinaryImage J N W) := by
  obtain ⟨n,hn⟩ := power
  exact ⟨mul,finite_action (F := F) X,line X q W,C.line_stable X q,W,rfl,
    C.stable,by rw [hn]; exact C.formal_power divide n,C.fixed_full,fun _ => Iff.rfl,
    mem_ordinaryImage F.orbits⟩

end Reduction

namespace Division
variable (F : Division π N E) (X : GlobalTorsion.Sequence f π L J)

/-- A rational point gives a class in the finite coefficient module
by taking differences of translates of one geometric division point. -/
theorem residual_cycle (x : A) (hx : ∀ g, M g x = x) :
    ∃ (c : cycles L N) (a : A), F.φ a = x ∧ delta M a = E.i ∘ (X.mapZ N c).val := by
  obtain ⟨a,rfl⟩ := F.onto x
  have kill (g : G) : F.φ (delta M a g) = 0 := by
    rw [delta,map_sub,F.commute,hx,sub_self]
  obtain ⟨b,hb⟩ := F.geometric_cycle a (fun g => F.kernel _ (kill g))
  have lift (g : G) : ∃ x, X.i x = b.val g := by
    apply (X.exactness _).mp
    apply E.injective
    rw [← F.scalar,show E.i (b.val g) = delta M a g from congrFun hb g,kill,map_zero]
  choose c hc using lift
  have e : X.i ∘ c = b.val := funext hc
  have lc := (X.lc_iff (N := N) c).mp (e.symm ▸ (show LC₁ N b.val from b.property.1))
  have closed := (X.closed_iff c).mp (e.symm ▸ (show d1 J b.val = 0 from b.property.2))
  refine ⟨⟨c,lc,closed⟩,a,rfl,?_⟩
  change delta M a = E.i ∘ (X.i ∘ c)
  rw [e,hb]

/-- Equality of residual classes forces division of the difference
in the rational point group itself. -/
theorem residual_difference (c d : cycles L N) (a b : A)
    (hc : delta M a = E.i ∘ (X.mapZ N c).val)
    (hd : delta M b = E.i ∘ (X.mapZ N d).val)
    (e : (boundaries L N).mkQ c = (boundaries L N).mkQ d) :
    ∃ z, (∀ g, M g z = z) ∧ F.φ z = F.φ a - F.φ b := by
  obtain ⟨x,hx⟩ := (class_eq _ _).mp e
  refine ⟨a-b-E.i (X.i x),fun g => ?_,?_⟩
  · have ea : M g a - a = E.i (X.i (c.val g)) := congrFun hc g
    have eb : M g b - b = E.i (X.i (d.val g)) := congrFun hd g
    have ex : M g (E.i (X.i x)) - E.i (X.i x) = (M g a - a) - (M g b - b) := by
      rw [ea,eb,← E.act,← X.equivariant,← map_sub,← map_sub,← map_sub,← map_sub]
      exact congrArg E.i (congrArg X.i (congrFun hx g))
    rw [map_sub,map_sub,← sub_eq_zero]
    calc
      _ = (M g a - a) - (M g b - b) - (M g (E.i (X.i x)) - E.i (X.i x)) := by abel
      _ = 0 := by rw [ex,sub_self]
  · rw [map_sub,map_sub,F.scalar,X.killed,map_zero,sub_zero]

end Division

namespace Reduction
variable [H.Normal] [Finite V] (C : Reduction F H B W)
    (X : GlobalTorsion.Sequence f π L J) (q : Function.Surjective f)
    (mul : MulCont N) (comp : Compact N)

omit [H.Normal] in
/-- A residual class belongs to the positive image exactly when its
infinite image belongs to the ordinary submodule. -/
theorem residual_test (x : H1 L N) :
    x ∈ LinearMap.range (positiveMap (C.positive X q mul)) ↔
      X.mapH N x ∈ ordinaryImage J N W :=
  (Ordinary.comparisons _ _ _ (C.control X q mul X.divide ⟨1,(pow_one π).symm⟩)).2 x

include comp in
/-- It suffices to test geometric membership only on residual positive classes. -/
theorem of_residual
    (test : ∀ x ∈ LinearMap.range (positiveMap (C.positive X q mul)), X.mapH N x ∈ kummer E N) :
    kummer E N = (ordinaryImage J N W).toAddSubgroup := by
  apply C.equality comp X.divide
  intro z hz e
  obtain ⟨x,rfl⟩ := (X.mapH_image F.orbits z).mpr e
  exact test x ((C.residual_test X q mul x).mpr hz)

include comp in
/-- Any family of distinct rational point cosets as large as the residual
positive group proves the infinite equality. -/
theorem of_points {ι : Type*} (a : ι → A) (rational : ∀ i g, M g (a i) = a i)
    (separate : ∀ i j, (∃ z, (∀ g, M g z = z) ∧ F.φ z = a i - a j) → i = j)
    (fin : Finite (LinearMap.range (positiveMap (C.positive X q mul))))
    (bound : Nat.card (LinearMap.range (positiveMap (C.positive X q mul))) ≤ Nat.card ι) :
    kummer E N = (ordinaryImage J N W).toAddSubgroup := by
  choose c b hb hc using fun i => F.residual_cycle X (a i) (rational i)
  let U := LinearMap.range (positiveMap (C.positive X q mul))
  letI : Finite U := fin
  have geom (i : ι) : X.mapH N ((boundaries L N).mkQ (c i)) ∈ kummer E N :=
    (mem_kummer (X.mapZ N (c i))).mpr ⟨b i,hc i⟩
  let u : ι → U := fun i => ⟨(boundaries L N).mkQ (c i),
    (C.residual_test X q mul _).mpr (C.le_ordinary comp X.divide (geom i))⟩
  have inj : Function.Injective u := by
    intro i j e
    apply separate i j
    rw [← hb,← hb]
    exact F.residual_difference X _ _ _ _ (hc i) (hc j) (congrArg Subtype.val e)
  apply C.of_residual X q mul comp
  intro x hx
  obtain ⟨i,hi⟩ := (inj.bijective_of_nat_card_le bound).2 ⟨x,hx⟩
  have e : (boundaries L N).mkQ (c i) = x := congrArg Subtype.val hi
  rw [← e]
  exact geom i

end Reduction
end Selmer.KummerPreimage.Wild

#print axioms Selmer.KummerPreimage.Wild.Reduction.finite_action
#print axioms Selmer.KummerPreimage.Wild.Reduction.control
#print axioms Selmer.KummerPreimage.Wild.Division.residual_cycle
#print axioms Selmer.KummerPreimage.Wild.Division.residual_difference
#print axioms Selmer.KummerPreimage.Wild.Reduction.residual_test
#print axioms Selmer.KummerPreimage.Wild.Reduction.of_residual
#print axioms Selmer.KummerPreimage.Wild.Reduction.of_points
