import MRChecks.TopShift
import Mathlib.Tactic.Ring

/-!
# The two strings of inertia commutators

A string is written outside first. Only its last (innermost) inertia
value needs to vanish. The initial elements g,h can be arbitrary.
The scalar c i takes value one at a match and zero at a mismatch.
-/

noncomputable section
set_option autoImplicit false
namespace MRChecks.Inertia

open Finset MRChecks.Cochains MRChecks.TopShift MRChecks.Local

variable {G ι M N A K V W : Type} [Group G] [DecidableEq ι]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup A]
  [AddCommGroup V] [AddCommGroup W] [AddCommGroup K]
  [DistribMulAction G M] [DistribMulAction G N] [DistribMulAction G A]

def nested (τ : ι → G) (g : G) : List ι → G
  | [] => g
  | i :: l => comm (τ i) (nested τ g l)

def start (τ : ι → G) (x : G → M) : List ι → Prop
  | [] => True
  | i :: l => (l = [] → x (τ i) = 0) ∧ start τ x l

def fixes (τ : ι → G) (M : Type) [AddCommGroup M] [DistribMulAction G M] :=
  ∀ i g, ∀ u : M, comm (τ i) g • u = u

omit [DecidableEq ι] in
theorem kernel (τ : ι → G) (g : G) (l : List ι) (hl : l ≠ []) (hf : fixes τ M) :
    ∀ u : M, nested τ g l • u = u := by
  cases l with
  | nil => contradiction
  | cons i l => exact hf i _

structure Law (τ : ι → G) (x : G → M) (c : ι → ℤ) (coeff : M → Finset ι → V) : Prop where
  crossed : Crossed x
  kernel : fixes τ M
  inertia : ∀ i u, coeff (τ i • u - u) = shift i (c i) (coeff u)

theorem iterate (τ : ι → G) (x : G → M) (c : ι → ℤ) (coeff : M → Finset ι → V)
    (h : Law τ x c coeff) (g : G) (l : List ι) (zero : start τ x l) :
    coeff (x (nested τ g l)) = shifts c l (coeff (x g)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [start] at zero
    have same : nested τ g l • x (τ i) = x (τ i) := by
      by_cases hl : l = []
      · rw [zero.1 hl,smul_zero]
      · exact kernel τ g l hl h.kernel _
    rw [nested,crossed_comm x h.crossed _ _ (h.kernel i _),same,sub_self,sub_zero,
        h.inertia,ih zero.2,shifts]

omit [DecidableEq ι] in
theorem neg_prod (c : ι → ℤ) (l : List ι) :
    (l.map (-c)).prod = (-1:ℤ)^l.length * (l.map c).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,Pi.neg_apply,ih,List.length_cons,pow_succ]
    ring

omit [DecidableEq ι] in
theorem signs (c : ι → ℤ) (l r : List ι) :
    (r.map c).prod * (l.map (-c)).prod =
    ((l.map c).prod * (r.map (-c)).prod) * (-1:ℤ)^(l.length+r.length) := by
  have e : ((-1:ℤ)^r.length)^2 = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,neg_one_sq,one_pow]
  rw [neg_prod,neg_prod,pow_add]
  calc
    _ = (r.map c).prod * ((-1:ℤ)^l.length * (l.map c).prod) * ((-1:ℤ)^r.length)^2 := by
      rw [e,mul_one]
    _ = _ := by ring

/-- The *increment* on an arbitrary background group element σ, not
merely the value at the final commutator. -/
theorem increment (B : M →+ N →+ A)
    (x : G → M) (hx : Crossed x) (y : G → N) (b : G → A)
    (hb : ∀ g h, d1 b g h = cup B x y g h) (u v σ : G)
    (hu : ∀ a : M, u • a = a) (hv : ∀ a : M, v • a = a)
    (hu' : ∀ a : N, u • a = a) (hv' : ∀ a : N, v • a = a)
    (hu'' : ∀ a : A, u • a = a) (hv'' : ∀ a : A, v • a = a) :
    b (comm u v * σ) - b σ = -B (x u) (y v) + B (x v) (y u) := by
  have hc (a : A) : comm u v • a = a := by
    have e := congrArg (fun w : G => w • a) (comm_mul u v)
    simpa only [mul_smul, hu'', hv''] using e
  have z := hb (comm u v) σ
  simp only [d1,cup,hc,crossed_comm_kernel x hx u v hu hv,map_zero,
    AddMonoidHom.zero_apply] at z
  rw [← secondary_comm B x hx y b hb u v hu hv hu' hv' hu'' hv'']
  simpa only [neg_sub] using (eq_neg_of_add_eq_zero_right z).symm

/-- Complete sign and support calculation for the old paired reading.
The prefactor is zero at mismatches and a unit at matches. -/
theorem translate (τ : ι → G) (B : M →+ N →+ A) (β : V →+ W →+ K)
    (x : G → M) (y : G → N) (b : G → A)
    (X : M → Finset ι → V) (Y : N → Finset ι → W)
    (c : ι → ℤ) (hx : Law τ x c X) (hy : Law τ y (-c) Y)
    (hb : ∀ g h, d1 b g h = cup B x y g h)
    (fixed : fixes τ A) (proj : A →+ K) (J : Finset ι)
    (prod : ∀ m n, proj (B m n) = top β J (X m) (Y n))
    (l r : List ι) (nl : l ≠ []) (nr : r ≠ []) (hl : l.Nodup) (hr : r.Nodup)
    (sl : start τ x l) (sr : start τ x r) (tl : start τ y l) (tr : start τ y r)
    (il : l.toFinset ⊆ J) (ir : r.toFinset ⊆ J) (dis : Disjoint l.toFinset r.toFinset)
    (g h σ : G) :
    let H := J \ (l.toFinset ∪ r.toFinset)
    proj (b (comm (nested τ g l) (nested τ h r) * σ)) - proj (b σ) =
      -(((l.map c).prod * (r.map (-c)).prod) •
        (top β H (X (x g)) (Y (y h)) -
         (-1:ℤ)^(l.length+r.length) • top β H (X (x h)) (Y (y g)))) := by
  have ir' : r.toFinset ⊆ J \ l.toFinset :=
    fun _ hh => mem_sdiff.mpr ⟨ir hh,fun h' => Finset.disjoint_left.mp dis h' hh⟩
  have il' : l.toFinset ⊆ J \ r.toFinset :=
    fun _ hh => mem_sdiff.mpr ⟨il hh,fun h' => Finset.disjoint_left.mp dis hh h'⟩
  dsimp only
  rw [← map_sub,increment B x hx.crossed y b hb _ _ σ
      (kernel τ g l nl hx.kernel) (kernel τ h r nr hx.kernel)
      (kernel τ g l nl hy.kernel) (kernel τ h r nr hy.kernel)
      (kernel τ g l nl fixed) (kernel τ h r nr fixed),
    map_add,map_neg,prod,prod,iterate τ _ _ _ hx g l sl,iterate τ _ _ _ hx h r sr,
    iterate τ _ _ _ hy g l tl,iterate τ _ _ _ hy h r tr,
    paired _ _ _ _ _ _ l r hl hr il ir', paired _ _ _ _ _ _ r l hr hl ir il',
    union_comm r.toFinset, signs c l r, mul_smul _ ((-1:ℤ)^(l.length+r.length)),smul_sub]
  abel

end MRChecks.Inertia
#print axioms MRChecks.Inertia.translate
