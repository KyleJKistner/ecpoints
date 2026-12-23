import MRField.Release.QACornerInterpolant
import MRField.Release.QACornerGeometry
import MRField.Release.QACornerTests

/-! # The two inertia estimates on a punctured panel

At the old option the common shift drops out of differences on the
whole face. It suffices to normalize one active value there and one
at the new option. Work after the specified linear projection, with
the same denominator as in the divided polynomial.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 8700
namespace QACorner.Grid
open MRField MRField.Orbit Finset QAInterp
open MRChecks.Power MRChecks.Interpolation
open scoped Classical
variable {K : Type} [Field K] [NumberField K] (A : SAV.AbVar K)
    {p t m l M : ℕ} [hp : Fact p.Prime]
    (F : QAInterp.Grid K p m t l M) (u v : Fin l → Fin M)
    (b : Bool) (z : Fin l) (J : Finset (Fin l))
local notation "G" => SAV.GK K
local notation "π" => Coeff.pi p t
local notation "T" => QAInterp.Trace A p t
local notation "D" => insert z J
local notation "η" => atVertex F u v b
local notation "sig" => actSign p t b
local notation "B" => QAInterp.base F u v sig (actionOn A p t)
local notation "q" => trace A p t
local notation "a" => QAInterp.slope F u v sig

open OAI.NumberTheory.Transcendence Arith Arith.Local

theorem action_fixed (i : Point) (ok : Good.sound A p i.1)
    (g : Point.group K i) (hg : g.val ∈ inertia i.1.val) (x : T) :
    actionOn A p t (Point.map K i g) x = x := by
  apply tower_ext
  intro n j
  rw [show actionOn A p t (Point.map K i g) =
    liftRep (pointAction A K) p t (Point.map K i g) from rfl,lift_val]
  have r := ramified p t (pointAction A K) 1 (IsLocallyConstant.const (1 : Indices p t))
  exact Kummer.sound_split A (r := i.1) i.2 ok g hg n _ <|
    congrFun (congrArg Subtype.val (r.killed ((q).killed n x))) j

omit [NumberField K] in
theorem common {d n : ℕ} (τ : Fin l → Fin M → G) (list : Fin d → G)
    (x : Finset (Fin l) → G → T) (out : z ∉ J) (mono : QAInterp.Mono π τ list u v J x n)
    (H : Finset (Fin l)) (sub : H ⊆ J) :
    x H (τ z (u z)) - x ∅ (τ z (u z)) ∈ multiples π n T := by
  have hn : z ∉ H := fun h => out (sub h)
  have eq := congrFun (congrArg Prod.fst (mono H sub ∅ (empty_subset _))) z
  change (Submodule.Quotient.mk (x H (τ z (vertex u v H z))) : Dig π n T) =
    Submodule.Quotient.mk (x ∅ (τ z (vertex u v ∅ z))) at eq
  simp only [vertex,hn,ite_false,notMem_empty] at eq
  exact (Submodule.Quotient.eq _).mp eq

variable {A F u v b z J} (P : Interpolant A F u v b z J)
    {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    (f : QAInterp.Trace A p t →ₗ[Coeff.O p t] V)
    {h : ℕ} (d : Facets.Division P.facets f h)
local notation "R" => QAInterp.rot F u v sig
local notation "X" => QAInterp.shifted F u v sig (actionOn A p t) (Interpolant.x P)
  (Interpolant.shift P)

def Interpolant.normal (S : Finset (Fin l)) (g : G) (n : ℕ) :=
  f (P.x S g - QAInterp.digit (R S g) • P.shift) ∈ multiples π n V

theorem Interpolant.raise {S : Finset (Fin l)} (sub : S ⊂ D) {g : G}
    (quiet : actionOn A p t g P.shift = P.shift) {n : ℕ} (norm : P.normal f S g n) :
    f (eval π (P.facets.raw g) S) ∈ multiples π (n+1) V := by
  obtain ⟨y,hy⟩ := norm
  refine ⟨y,?_⟩
  have eq : X S g = π • (P.x S g - QAInterp.digit (R S g) • P.shift) := by
    change π • P.x S g - weight F u v sig S g • actionOn A p t g P.shift + P.shift = _
    rw [quiet,weight,← digit_eq,add_smul,one_smul,mul_smul,smul_sub]
    abel
  rw [show eval π (P.facets.raw g) S = X S g from P.valid.2.1 g S sub,eq,
    map_smul,hy,pow_succ' π,mul_smul]

theorem Interpolant.old {g : G} (quiet : actionOn A p t g P.shift = P.shift)
    (norm : P.normal f ∅ g h)
    (same : ∀ S ⊆ J, η S g = η ∅ g)
    (common : ∀ S ⊆ J, f (P.x S g - P.x ∅ g) ∈ multiples π (h + #J) V) :
    d.facets.OldSilent g := by
  have sub (S) (hs : S ⊆ J) : S ⊂ D := Finset.ssubset_of_subset_of_ssubset hs (ssubset_insert P.out)
  apply d.anchor g (P.raise f (sub ∅ (empty_subset _)) quiet norm)
  intro S hs
  have ew : weight F u v sig S g = weight F u v sig ∅ g :=
    congrArg (fun c : Indices p t => scalar p t c⁻¹) (same S hs)
  have eq : X S g - X ∅ g = π • (P.x S g - P.x ∅ g) := by
    rw [QAInterp.shifted,QAInterp.shifted,QAInterp.base,QAInterp.base,ew,
      add_sub_add_right_eq_sub,sub_sub_sub_cancel_right,smul_sub]
  obtain ⟨y,hy⟩ := common S hs
  refine ⟨y,?_⟩
  rw [show eval π (P.facets.raw g) S = X S g from P.valid.2.1 g S (sub S hs),
    show eval π (P.facets.raw g) ∅ = X ∅ g from P.valid.2.1 g ∅ (sub ∅ (empty_subset _)),
    eq,map_smul,hy,← Nat.add_assoc,pow_succ' π,mul_smul]

theorem Interpolant.new {g : G} (many : J.Nonempty)
    (quiet : actionOn A p t g P.shift = P.shift) (norm : P.normal f {z} g (h+1)) :
    eval π (d.facets.raw g) {z} ∈ multiples π 2 V := by
  have sub : ({z} : Finset (Fin l)) ⊂ D := by
    refine ⟨singleton_subset_iff.mpr (mem_insert_self _ _),fun h => ?_⟩
    obtain ⟨i,hi⟩ := many
    exact P.out ((mem_singleton.mp (h (mem_insert_of_mem hi))) ▸ hi)
  exact d.fresh g many (P.raise f sub quiet norm)

end QACorner.Grid
#print axioms QACorner.Grid.action_fixed
#print axioms QACorner.Grid.common
#print axioms QACorner.Grid.Interpolant.raise
#print axioms QACorner.Grid.Interpolant.old
#print axioms QACorner.Grid.Interpolant.new
