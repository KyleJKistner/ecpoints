import Bridge.Weil

/-!
# Comparison with the integral Galois representation

One linear isomorphism realizes all finite grids, the action and the pairing.
The final determinant identity also applies in the archive's own chosen basis.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ECPoints.Tate

open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Selmer.KummerPreimage Selmer.SwitchRing.Frame Arithmetic TateData
open WeierstrassCurve
open scoped Matrix

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)

abbrev T := (data E p).T

theorem ext {x y : T E p} (h : ∀ n, (data E p).coord n x = (data E p).coord n y) :
    x = y :=
  Subtype.ext (funext fun n => congrArg Subtype.val (h n))

def lift (v : Lane p) : T E p :=
  ⟨fun n => (grid E p).node n v,
    by simpa using (grid E p).kill 0 v,
    fun n => ((data E p).phi _).trans ((grid E p).compat n v).symm⟩

theorem coord_lift (v : Lane p) (n : ℕ) :
    (data E p).coord n (lift E p v) = atLevel E p n v := rfl

theorem lift_bijective : Function.Bijective (lift E p) := by
  constructor
  · intro v w h
    exact (grid E p).detect fun k => congrArg (fun x : T E p => x.val k) h
  · intro x
    obtain ⟨v,hv⟩ := (grid E p).thread (fun k => (data E p).tower.t k x)
      (fun k => (power E p k _).symm.trans ((data E p).tower.killed k x))
      (fun k => ((data E p).tower.step k x).symm.trans ((data E p).phi _))
    exact ⟨v,Subtype.ext (funext hv)⟩

def linear : Lane p →ₗ[ℤ_[p]] T E p where
  toFun := lift E p
  map_add' v w := Subtype.ext (funext fun k => map_add ((grid E p).node k) v w)
  map_smul' r v := by
    apply ext E p
    intro n
    rw [RingHom.id_apply,coord_smul,coord_lift,coord_lift,← map_zsmul,node_eq]
    intro i
    simp only [Pi.smul_apply,smul_eq_mul,zsmul_eq_mul,map_mul,map_intCast,
      (data E p).approx_proj]

def coordinates : Lane p ≃ₗ[ℤ_[p]] T E p :=
  LinearEquiv.ofBijective (linear E p) (lift_bijective E p)

theorem coord (v : Lane p) (n : ℕ) :
    (data E p).coord n (coordinates E p v) = atLevel E p n v := rfl

theorem intertwine (g : GQ) (v : Lane p) :
    (data E p).action g (coordinates E p v) =
      coordinates E p ((rep E p).rho g *ᵥ v) := by
  apply ext E p
  intro n
  rw [coord_translate, coord, coord, translates]

theorem matrix :
    matrices (data E p).action (coordinates E p) = (rep E p).rho := by
  apply MonoidHom.ext
  intro g
  apply Matrix.ext_of_mulVec_single
  intro j
  change actionColumns _ _ _ *ᵥ _ = _
  rw [actionColumns_apply,intertwine,LinearEquiv.symm_apply_apply]

theorem integral (v w : Lane p) :
    (levels E p).integral (coordinates E p v) (coordinates E p w) = Jet.area v w := by
  apply (data E p).all_proj
  intro n
  rw [WeilLevels.integral_reduce,coord,coord]
  exact pair_node E p n v w

theorem determinant (b : Lane p ≃ₗ[ℤ_[p]] T E p) (g : GQ) :
    (matrices (data E p).action b g).det = character p g := by
  rw [Matrix.det_fin_two]
  exact (weil_determinant b (data E p).action (levels E p).integral
    (levels E p).alternating (levels E p).nonzero (character p) (levels E p).equivariant g).symm

end ECPoints.Tate
#print axioms ECPoints.Tate.matrix
#print axioms ECPoints.Tate.integral
#print axioms ECPoints.Tate.determinant
