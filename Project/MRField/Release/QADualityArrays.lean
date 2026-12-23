import MRField.Release.QADualityCoordinate

/-!
# Passing an ordinary coordinate system through the trace kernel

The comparison is injective and intertwines any rational matrix, with
no change of marking. The integral period generators already supply
a basis after scalar extension.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 5100
namespace QADuality.Regular
open MRField Orbit Matrix
open scoped Classical
variable (p a : ℕ) [hp : Fact p.Prime]
local notation "C" => Indices p a
local notation "H" => LastStep p a
local notation "t" => generator (p^(a+1))
local notation "h₀" => (generator (p^(a+1)))^(p^a)
local notation "R" => ℚ_[p]
local notation "L" => Cyclo.L p a
local notation "ζ" => Cyclo.zeta p a
local notation "W" => space p a
variable {M n : Type} [AddCommGroup M] (f : M →+ (n → ℚ_[p]))
local notation "V" => Points p a M

def column (x : V) (j : n) : W :=
  ⟨fun i => f (x.val i) j,fun i => by
    have h := congrArg f ((Orbit.mem.mp x.prop) i)
    unfold Orbit.trace at h
    rw [map_zero,map_sum] at h
    simpa only [Orbit.trace,Finset.sum_apply,Pi.zero_apply] using congrFun h j⟩

def array : V →+ (n → L) :=
  AddMonoidHom.mk' (fun x j => coord p a (column p a f x j)) (fun x y => by
    funext j
    have e : column p a f (x+y) j = column p a f x j + column p a f y j :=
      Subtype.ext (funext fun i => congrFun (map_add f (x.val i) (y.val i)) j)
    exact (congrArg (coord p a) e).trans (map_add _ _ _))

theorem array_apply (x : V) (j : n) : array p a f x j = coord p a (column p a f x j) := rfl

theorem array_injective (h : Function.Injective f) :
    Function.Injective (array p a f) := by
  intro x y eq
  apply Subtype.ext
  funext i
  apply h
  funext j
  have e : column p a f x j = column p a f y j := (coord p a).injective (congrFun eq j)
  exact congrArg (fun w : W => w.val i) e

theorem array_rotate (x : V) : array p a f (root p a M x) = ζ • array p a f x :=
  funext fun j => coord_rotate p a (column p a f x j)

theorem array_scalar (T : M →+ M) (c : R) (h : ∀ y, f (T y) = c • f y) (x : V) :
    array p a f (Orbit.map H T x) = c • array p a f x := by
  funext j
  have e : column p a f (Orbit.map H T x) j = c • column p a f x j :=
    Subtype.ext (funext fun i => congrFun (h (x.val i)) j)
  exact (congrArg (coord p a) e).trans (map_smul _ _ _)

theorem array_matrix [Fintype n] (T : M →+ M) (B : Matrix n n R)
    (h : ∀ y, f (T y) = B *ᵥ f y) (x : V) :
    array p a f (Orbit.map H T x) = B.map (algebraMap R L) *ᵥ array p a f x := by
  funext j
  have e : column p a f (Orbit.map H T x) j = ∑ i, B j i • column p a f x i := by
    apply Subtype.ext
    funext g
    refine (congrFun (h (x.val g)) j).trans ?_
    simp only [mulVec,dotProduct,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,
      Pi.smul_apply,smul_eq_mul]
    rfl
  rw [array_apply,e,map_sum]
  unfold mulVec dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,Algebra.smul_def];rfl

def sample (x : M) : V :=
  ⟨fun i => (Pi.single 1 x : C → M) (h₀*i) - (Pi.single 1 x : C → M) i,
    Orbit.difference H (Pi.single 1 x) ⟨h₀,by rw [last_group];exact Subgroup.mem_zpowers _⟩⟩

theorem sample_column (x : M) (j : n) :
    column p a f (sample p a x) j = f x j • seed p a := by
  apply Subtype.ext
  funext i
  change f ((Pi.single 1 x : C → M) (h₀*i) - (Pi.single 1 x : C → M) i) j =
    f x j • ((Pi.single 1 1 : C → R) (h₀*i) - (Pi.single 1 1 : C → R) i)
  rw [map_sub,Pi.sub_apply,smul_sub]
  have s (g : C) : f ((Pi.single 1 x : C → M) g) j =
      f x j • (Pi.single 1 1 : C → R) g := by
    by_cases e : g = 1 <;> simp [e]
  rw [s,s]

theorem sample_array (x : M) (j : n) :
    array p a f (sample p a x) j = algebraMap R L (f x j) := by
  rw [array_apply,sample_column,map_smul,coord_seed,Algebra.smul_def,mul_one]

theorem array_basis [DecidableEq n] (x : M) (j : n) (h : f x = Pi.single j 1) :
    array p a f (sample p a x) = Pi.single j 1 := by
  funext i
  rw [sample_array,h]
  simp [Pi.single_apply]

end QADuality.Regular
#print axioms QADuality.Regular.array_injective
#print axioms QADuality.Regular.array_rotate
#print axioms QADuality.Regular.array_matrix
#print axioms QADuality.Regular.array_basis
