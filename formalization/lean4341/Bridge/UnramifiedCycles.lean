import Bridge.EulerRank
import Selmer.GoodPlaceLocal

/-!
# Cocycles unramified over a procyclic quotient

We use the archive's `placeCycles` and `GoodPlace.zero_by_density`.
For finite coefficients the converse to uniqueness follows by raising
one finite affine permutation of the inertia-fixed subspace to profinite
powers. This works for ramified actions and in residue characteristic.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
namespace ECPoints.Local.Unramified
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open Representation Function Module Filter
open Selmer ResidualRows Primitive Bar Boundary ContinuousFibre
open scoped Topology

variable {G k V : Type} [Group G] [TopologicalSpace G] [Field k] [AddCommGroup V] [Module k V]
  {I : Subgroup G} {F : G} {μ : Representation k G V}

/-- A degree homomorphism with prescribed kernel and arithmetic Frobenius lift. -/
structure Degree (I : Subgroup G) (F : G) where
  d : G →* Multiplicative ZHat
  cont : Continuous d
  ker : d.ker = I
  frob : d F = Multiplicative.ofAdd 1

namespace Degree

theorem trivial (D : Degree I F) {i : G} : D.d i = 1 ↔ i ∈ I := by
  rw [← MonoidHom.mem_ker, D.ker]

theorem conj (D : Degree I F) (g i : G) (hi : i ∈ I) : g⁻¹ * i * g ∈ I := by
  rw [← D.trivial, map_mul, map_mul, map_inv, D.trivial.mpr hi, mul_one, inv_mul_cancel]

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem section_apply (D : Degree I F) (z : ZHat) :
    D.d (ZHat.pow F z) = Multiplicative.ofAdd z := by
  have hc : Continuous (fun a : ZHat => ZHat.pow F a) :=
    ZHat.continuous_pow.comp (continuous_const.prodMk continuous_id')
  refine ZHat.denseRange_natCast.induction_on z
    (isClosed_eq (D.cont.comp hc) continuous_ofAdd) ?_
  intro n
  rw [ZHat.pow_natCast, map_pow, D.frob, ← ofAdd_nsmul]
  simp

/-- The archive's density condition follows from the degree quotient. -/
theorem generates (D : Degree I F) : GoodPlace.Generates (𝓝) I F := by
  intro g U hU
  let z := (D.d g).toAdd
  let i := (ZHat.pow F z)⁻¹ * g
  have hi : i ∈ I := by
    rw [← D.trivial]
    dsimp only [i]
    rw [map_mul, map_inv, D.section_apply]
    exact inv_mul_cancel _
  have hc : Continuous (fun a : ZHat => ZHat.pow F a * i) :=
    (ZHat.continuous_pow.comp (continuous_const.prodMk continuous_id')).mul continuous_const
  have h : {a : ZHat | ZHat.pow F a * i ∈ U} ∈ 𝓝 z := by
    apply hc.continuousAt.preimage_mem_nhds
    simpa only [i, mul_inv_cancel_left] using hU
  obtain ⟨W,hW,op,mem⟩ := mem_nhds_iff.mp h
  obtain ⟨n,hn⟩ := ZHat.denseRange_natCast.exists_mem_open op ⟨z,mem⟩
  refine ⟨n,i,hi,?_⟩
  rw [← ZHat.pow_natCast]
  exact hW hn

end Degree

/-- Functions that vanish on the designated subgroup. -/
def vanishing (k V : Type) [Field k] [AddCommGroup V] [Module k V] (I : Subgroup G) :
    Submodule k (G → V) where
  carrier := {c | ∀ i ∈ I, c i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {_ _} ha hb i hi => by rw [Pi.add_apply, ha i hi, hb i hi, add_zero]
  smul_mem' := fun r _ ha i hi => by rw [Pi.smul_apply, ha i hi, smul_zero]

/-- Unramified cocycles in the archive's actual local complex. -/
def cycles (μ : Representation k G V) (I : Subgroup G) :
    Submodule k (placeCycles μ (𝓝)) :=
  (vanishing k V I).comap (placeCycles μ (𝓝)).subtype

/-- The inertia-fixed subspace of the coefficients. -/
def fixed (μ : Representation k G V) (I : Subgroup G) : Submodule k V :=
  Representation.invariants (μ.comp I.subtype)

omit [TopologicalSpace G] in
theorem mem_fixed (v : V) : v ∈ fixed μ I ↔ ∀ i ∈ I, μ i v = v := by
  rw [fixed, Representation.mem_invariants]
  exact ⟨fun h i hi => h ⟨i,hi⟩, fun h i => h i.val i.property⟩

theorem vanishes (a : cycles μ I) (i : G) (hi : i ∈ I) :
    a.val.val i = 0 := a.property i hi

theorem cocycle (a : cycles μ I) (g h : G) :
    a.val.val (g * h) = μ g (a.val.val h) + a.val.val g := by
  have e : μ g (a.val.val h) - a.val.val (g*h) + a.val.val g = 0 :=
    congrFun (congrFun (show d1 μ a.val.val = 0 from a.val.property.2) g) h
  exact (sub_eq_zero.mp (by rw [add_sub_right_comm]; exact e)).symm

theorem value_fixed (D : Degree I F) (a : cycles μ I) (g : G) :
    a.val.val g ∈ fixed μ I := by
  rw [mem_fixed]
  intro i hi
  have e : i*g = g*(g⁻¹*i*g) := by group
  have t := cocycle a i g
  rw [e, cocycle, vanishes a i hi, vanishes a _ (D.conj g i hi), map_zero,
      zero_add, add_zero] at t
  exact t.symm

def evaluate (D : Degree I F) (μ : Representation k G V) : cycles μ I →ₗ[k] fixed μ I where
  toFun a := ⟨a.val.val F, value_fixed D a F⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Profinite
variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem evaluate_injective (D : Degree I F) (μ : Representation k G V) :
    Injective (evaluate D μ) := by
  intro a b e
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply Subtype.ext
  apply GoodPlace.zero_by_density (J := μ) D.generates (a - b).val (vanishes (a-b))
  exact sub_eq_zero.mpr (congrArg Subtype.val e)
end Profinite


/-- The action of `G` on its inertia-fixed vectors. -/
def action (D : Degree I F) (μ : Representation k G V) :
    Representation k G (fixed μ I) :=
  μ.subrepresentation (fixed μ I) fun g v hv => by
    apply (mem_fixed _).mpr
    intro i hi
    have e : i*g = g*(g⁻¹*i*g) := by group
    have h := (mem_fixed v).mp hv _ (D.conj g i hi)
    rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, h]

theorem action_apply (D : Degree I F) (g : G) (v : fixed μ I) :
    (action D μ g v).val = μ g v.val := rfl

theorem inertial_action (D : Degree I F) (i : G) (hi : i ∈ I) (v : fixed μ I) :
    action D μ i v = v := Subtype.ext ((mem_fixed _).mp v.property i hi)

/-- Translation by `v` after the linear action of `F` on the fixed subspace. -/
def affine (D : Degree I F) (v : fixed μ I) : Equiv.Perm (fixed μ I) where
  toFun x := action D μ F x + v
  invFun x := action D μ F⁻¹ (x - v)
  left_inv x := by
    dsimp only
    rw [add_sub_cancel_right, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, Module.End.one_apply]
  right_inv x := by
    dsimp only
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply, sub_add_cancel]

theorem affine_apply (D : Degree I F) (v x : fixed μ I) :
    affine D v x = action D μ F x + v := rfl

theorem affine_pow (D : Degree I F) (v x : fixed μ I) (n : ℕ) :
    (affine D v ^ n) x = action D μ (F ^ n) x + (affine D v ^ n) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      affine_apply, affine_apply, ih, map_add, map_mul, Module.End.mul_apply, add_assoc]

section Profinite
variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- A locally constant function is determined by values on the Frobenius cosets. -/
theorem Degree.extension (D : Degree I F) {A : Type} {a b : G → A}
    (ha : IsLocallyConstant a) (hb : IsLocallyConstant b)
    (h : ∀ n : ℕ, ∀ i ∈ I, a (F^n*i) = b (F^n*i)) (g : G) : a g = b g := by
  obtain ⟨n,i,hi,hg⟩ := D.generates g _
    ((IsLocallyConstant.iff_eventually_eq _).mp (ha.prodMk hb) g)
  have e : (a (F ^ n * i), b (F ^ n * i)) = (a g, b g) := hg
  exact (congrArg Prod.fst e).symm.trans ((h n i hi).trans (congrArg Prod.snd e))

theorem degree_pow_mul (D : Degree I F) (n : ℕ) (i : G) (hi : i ∈ I) :
    (D.d (F^n*i)).toAdd = (n : ZHat) := by
  rw [map_mul, D.trivial.mpr hi, mul_one, ← ZHat.pow_natCast, D.section_apply]
  rfl
end Profinite


section Profinite
variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [Finite V]

/-- Every inertia-fixed value occurs. The affine permutation is finite, so the
profinite powers of its action are locally constant, including when `p = q`. -/
theorem evaluate_surjective (D : Degree I F) (lc : IsLocallyConstant μ) :
    Surjective (evaluate D μ) := by
  intro v
  let : TopologicalSpace (Equiv.Perm (fixed μ I)) := ⊥
  let : DiscreteTopology (Equiv.Perm (fixed μ I)) := ⟨rfl⟩
  let T := affine D v
  let P : G → Equiv.Perm (fixed μ I) := fun g => ZHat.pow T (D.d g).toAdd
  have cp : Continuous P := (ZHat.continuous_powHom T).comp D.cont
  have lp (x : fixed μ I) : IsLocallyConstant (fun g => (P g x).val) :=
    (IsLocallyConstant.of_discrete (fun s : Equiv.Perm (fixed μ I) => (s x).val)).comp_continuous cp
  have lin (x : fixed μ I) (g : G) :
      (P g x).val = μ g x.val + (P g 0).val := by
    apply D.extension (lp x) ((lc.comp (fun l => l x.val)).add (lp 0)) _ g
    intro n i hi
    change (ZHat.pow T (D.d (F^n*i)).toAdd x).val =
      μ (F^n*i) x.val + (ZHat.pow T (D.d (F^n*i)).toAdd 0).val
    rw [degree_pow_mul D n i hi, ZHat.pow_natCast, map_mul, Module.End.mul_apply,
      (mem_fixed _).mp x.property i hi]
    exact congrArg Subtype.val (affine_pow D v x n)
  let c : G → V := fun g => (P g 0).val
  have crossed : d1 μ c = 0 := by
    funext g h
    have mul : P (g*h) = P g * P h := by
      dsimp only [P]
      rw [map_mul]
      exact ZHat.pow_add T _ _
    change μ g (P h 0).val - (P (g*h) 0).val + (P g 0).val = 0
    rw [mul, Equiv.Perm.mul_apply, lin (P h 0) g]
    abel
  have van : ∀ i ∈ I, c i = 0 := by
    intro i hi
    dsimp only [c,P]
    rw [D.trivial.mpr hi]
    change (ZHat.pow T 0 0).val = 0
    rw [ZHat.pow_zero, Equiv.Perm.one_apply]
    rfl
  let a : cycles μ I := ⟨⟨c,(IsLocallyConstant.iff_eventually_eq _).mp (lp 0),crossed⟩,van⟩
  refine ⟨a,?_⟩
  change ZHat.pow T (D.d F).toAdd 0 = v
  rw [D.frob]
  change ZHat.pow T 1 0 = v
  rw [ZHat.pow_one]
  exact (affine_apply D v 0).trans (by rw [map_zero, zero_add])

/-- Evaluation at an arithmetic Frobenius gives an isomorphism already on cocycles. -/
def evalEquiv (D : Degree I F) (lc : IsLocallyConstant μ) :
    cycles μ I ≃ₗ[k] fixed μ I :=
  LinearEquiv.ofBijective (evaluate D μ)
    ⟨evaluate_injective D μ, evaluate_surjective D lc⟩

theorem evalEquiv_apply (D : Degree I F) (lc : IsLocallyConstant μ) (a : cycles μ I) :
    (evalEquiv D lc a).val = a.val.val F := rfl

end Profinite
#print axioms Degree.generates
#print axioms evaluate_injective
#print axioms evaluate_surjective
#print axioms evalEquiv
end ECPoints.Local.Unramified
