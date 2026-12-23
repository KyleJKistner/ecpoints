import MRChecks.Directions

/-!
# Uniform readings from a finite Galois record

The cochain modules and actions can differ from box to box. One element
of the abelian fiber supplies all readings simultaneously. The first
two coordinates in the final commutator can start in the entire group.
-/

noncomputable section
set_option autoImplicit false
namespace MRChecks.Fresh

open Finset Submodule MRChecks.Cochains MRChecks.Local MRChecks.Inertia
open MRChecks.Directions MRChecks.Translation

variable {ι V W Label : Type} [DecidableEq ι] [DecidableEq Label]
    [AddCommGroup V] [AddCommGroup W] {p : ℕ} [Fact p.Prime]
    {G H C : Type} [Group G] [Group H] [CommGroup C] {J : Finset ι}

structure Sheet (G : Type) [Group G] (J : Finset ι) (β : V →+ W →+ ZMod p) where
  M : Type
  N : Type
  A : Type
  [mx : AddCommGroup M]
  [ny : AddCommGroup N]
  [ab : AddCommGroup A]
  [ax : DistribMulAction G M]
  [ay : DistribMulAction G N]
  [aa : DistribMulAction G A]
  x : G → M
  y : G → N
  b : G → A
  B : M →+ N →+ A
  X : M → Finset ι → V
  Y : N → Finset ι → W
  proj : A →+ ZMod p
  offset : ZMod p
  hb : ∀ g h, d1 b g h = cup B x y g h
  prod : ∀ m n, proj (B m n) = top β J (X m) (Y n)

attribute [instance] Sheet.mx Sheet.ny Sheet.ab Sheet.ax Sheet.ay Sheet.aa

variable {β : V →+ W →+ ZMod p} (s : Split J)
    (F : G → Slot ι Label → V × W)
    (τ : Cell s.pads Label → ι → G)
    (a : Cell s.pads Label) (c : Cell s.cells Label)
    (T : Sheet G J β)

/-- For the selected tuple a and cell c, read both coefficients on
the old faces. All the other coordinates are anchors there. -/
structure Old : Prop where
  coeff : ∀ (g : G) I, I ⊆ s.cells →
    (T.X (T.x g) I, T.Y (T.y g) I) = F g (cut c I)
  lawX : ∀ u, Law (τ u) T.x (s.matchAt u a) T.X
  lawY : ∀ u, Law (τ u) T.y (-s.matchAt u a) T.Y
  on_coeff : ∀ u, fixes (τ u) T.A
  normalX : ∀ u, start (τ u) T.x s.l ∧ start (τ u) T.x s.r
  normalY : ∀ u, start (τ u) T.y s.l ∧ start (τ u) T.y s.r

def value (g : G) := T.proj (T.b g) - T.offset

variable [Module (ZMod p) V] [Module (ZMod p) W]

/-- The signed form on the common projected coefficient spaces. -/
def Oriented (β : V →+ W →+ ZMod p)
    (D : (V × W) →ₗ[ZMod p] (V × W) →ₗ[ZMod p] ZMod p) :=
  ∀ u v, D u v = β u.1 v.2 - s.exponent • β v.1 u.2

variable {D : (V × W) →ₗ[ZMod p] (V × W) →ₗ[ZMod p] ZMod p}

theorem ordered (test : Old s F τ a c T) (orient : Oriented s β D) (g h : G) :
    top β s.cells (T.X (T.x g)) (T.Y (T.y h)) -
      s.exponent • top β s.cells (T.X (T.x h)) (T.Y (T.y g)) =
      ∑ j : Directions.Part s.cells, D (F g (left c j)) (F h (right c j)) := by
  rw [Readout.transpose, ← Finset.sum_coe_sort]
  refine sum_congr rfl ?_
  intro j _
  rw [orient, left,right,← test.coeff g _ (mem_powerset.mp j.property),
    ← test.coeff h _ sdiff_subset]

def mover (u : Cell s.pads Label) (g h : G) :=
  comm (nested (τ u) g s.l) (nested (τ u) h s.r)

theorem increment_at (test : Old s F τ a c T) (orient : Oriented s β D)
    (u : Cell s.pads Label) (g h σ : G) :
    value T (mover s τ u g h * σ) - value T σ =
      if u = a then (-(s.sign : ZMod p)) *
        (∑ j : Directions.Part s.cells, D (F g (left c j)) (F h (right c j))) else 0 := by
  have eq := translate (τ u) T.B β T.x T.y T.b T.X T.Y (s.matchAt u a)
    (test.lawX u) (test.lawY u) T.hb (test.on_coeff u) T.proj J T.prod s.l s.r
    s.nl s.nr s.hl s.hr (test.normalX u).1 (test.normalX u).2
    (test.normalY u).1 (test.normalY u).2 s.il s.ir s.dis g h σ
  change T.proj (T.b (mover s τ u g h * σ)) - T.proj (T.b σ) =
      -(_ • (top β s.cells (T.X (T.x g)) (T.Y (T.y h)) -
           s.exponent • top β s.cells (T.X (T.x h)) (T.Y (T.y g)))) at eq
  unfold value
  rw [sub_sub_sub_cancel_right, eq, ordered s F τ a c T test orient,s.mult]
  split
  · rw [zsmul_eq_mul,neg_mul]
  · rw [zero_smul,neg_zero]

variable (φ : G →* H) (κ : φ.ker →* C) (reading : C)
    (sheets : Cell s.pads Label → Cell s.cells Label → Sheet G J β)

abbrev Fiber := {x : φ.ker // κ x = reading}

def phase (σ : Fiber φ κ reading) (a : Cell s.pads Label) (c : Cell s.cells Label) :=
  value (sheets a c) (σ.val : G)

/-- A single permutation translates one entire row of the array. -/
theorem move (old : ∀ a c, Old s F τ a c (sheets a c)) (orient : Oriented s β D)
    (fixed : ∀ u i, φ (τ u i) = 1)
    (u : Cell s.pads Label) (g h : G) :
    ∃ b : ZMod p, b ≠ 0 ∧
      b • Pi.single u (fun c => ∑ j : Directions.Part s.cells,
        D (F g (left c j)) (F h (right c j))) ∈ translations (phase s φ κ reading sheets) := by
  obtain ⟨e,he⟩ := Readout.preserve φ κ reading (τ u) (fixed u) g h s.l s.r s.nl s.nr
  refine ⟨-(s.sign : ZMod p),by simp [Split.sign],e,?_⟩
  intro σ
  funext a c
  rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul]
  unfold phase
  rw [he, ← sub_eq_iff_eq_add']
  have inc := increment_at s F τ a c _ (old a c) orient u g h (σ.val : G)
  unfold mover at inc
  rw [inc]
  by_cases eq : u = a
  · subst a
    simp
  · rw [ite_eq_right eq,Pi.single_eq_of_ne (Ne.symm eq)]
    simp

variable [Fintype Label]
    (U : Slot ι Label → Submodule (ZMod p) (V × W))

theorem full (old : ∀ a c, Old s F τ a c (sheets a c)) (orient : Oriented s β D)
    (fixed : ∀ u i, φ (τ u i) = 1)
    (joint : Joint.isolates U (span (ZMod p) (Set.range F)))
    (nonzero : ∀ c : Cell s.cells Label, ∃ j : Directions.Part s.cells,
      ∃ x ∈ U (left c j), ∃ y ∈ U (right c j), D x y ≠ 0)
    (z : Cell s.pads Label → Cell s.cells Label → ZMod p) :
    z ∈ translations (phase s φ κ reading sheets) :=
  Joint.uniform U D F left right (parts _ _) joint nonzero (phase s φ κ reading sheets)
    (move s F τ φ κ reading sheets old orient fixed) z

/-- Equal counts for every prescribed vector of readings. No linear
disjointness of extensions occurs among the hypotheses. -/
theorem same (old : ∀ a c, Old s F τ a c (sheets a c)) (orient : Oriented s β D)
    (fixed : ∀ u i, φ (τ u i) = 1)
    (joint : Joint.isolates U (span (ZMod p) (Set.range F)))
    (nonzero : ∀ c : Cell s.cells Label, ∃ j : Directions.Part s.cells,
      ∃ x ∈ U (left c j), ∃ y ∈ U (right c j), D x y ≠ 0)
    (z w : Cell s.pads Label → Cell s.cells Label → ZMod p) :
    Nat.card {σ // phase s φ κ reading sheets σ = z} =
      Nat.card {σ // phase s φ κ reading sheets σ = w} :=
  same_sizes _ _ _ (full s F τ φ κ reading sheets U old orient fixed joint nonzero _)


end MRChecks.Fresh
#print axioms MRChecks.Fresh.increment_at
#print axioms MRChecks.Fresh.full
#print axioms MRChecks.Fresh.same
