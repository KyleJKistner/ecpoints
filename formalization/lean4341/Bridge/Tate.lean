import Bridge.Scalars
import OAI.NumberTheory.RankCircuits.XL.Reef.Tate
import OAI.NumberTheory.RankCircuits.XL.Reef.GeometryProof

/-!
# Instantiating the archived TateData for every rational elliptic curve

The acting group, residue homomorphism, point group, division and residual
coordinates all come from the concrete OpenAI realization and Mathlib.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ECPoints.Tate
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Selmer.SwitchRing.Frame.Arithmetic Selmer.KummerPreimage
open Filter Topology WeierstrassCurve
open scoped Matrix

variable (E : WeierstrassCurve ℚ)

abbrev Geom := Pt (spread E QB)

def act : GQ →* AddMonoid.End (Geom E) where
  toFun g := Pt.act (g : QB →+* QB)
  map_one' := AddMonoidHom.ext (fun P => Pt.act_id P)
  map_mul' g h := AddMonoidHom.ext (fun P => (Pt.act_act (h : QB →+* QB) P (g : QB →+* QB)).symm)

theorem orbit (P : Geom E) (g : GQ) :
    ∀ᶠ h in 𝓝 g, act E h P = act E g P := by
  filter_upwards [eventually_eval _ g P.x, eventually_eval _ g P.y] with h hx hy
  change Pt.act (h : QB →+* QB) P = Pt.act (g : QB →+* QB) P
  apply Pt.ext
  · simp
  · rw [Pt.x_act, Pt.x_act]; exact hx
  · rw [Pt.y_act, Pt.y_act]; exact hy

variable {E} {p : Nat.Primes} {V : GRep p}

def first (r : Realization E V) :
    Leaf p ≃+ (p.val : AddMonoid.End (Geom E)).ker := by
  let f := r.residue.codRestrict (p.val : AddMonoid.End (Geom E)).ker (fun x =>
    AddMonoidHom.mem_ker.mpr ((AddMonoid.End.natCast_apply p.val _).trans (r.residue_kill x)))
  refine AddEquiv.ofBijective f ⟨fun x y h => r.residue_injective (congrArg Subtype.val h),?_⟩
  intro P
  obtain ⟨x,hx⟩ := r.residue_full P.val
    ((AddMonoid.End.natCast_apply p.val _).symm.trans (AddMonoidHom.mem_ker.mp P.property))
  exact ⟨x,Subtype.ext hx⟩

variable (E) [E.IsElliptic] (p : Nat.Primes)

theorem realized : ∃ V : GRep p, Realizes E V :=
  @Reef.tate Reef.geometry E inferInstance p

def rep : GRep p := (realized E p).choose

def grid : Realization E (rep E p) := (realized E p).choose_spec.some

theorem divisible (P : Geom E) : ∃ Q, p.val • Q = P :=
  (Reef.geometry.fibrous (spread E QB)).divide p.property.ne_zero P

def data : TateData p.val (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (act E) (𝓝) where
  prime := (Nat.irreducible_iff_nat_prime p.val).mpr p.property
  size := Nat.card_zmod _
  ker := Bridge.residue p.val
  uniform := Bridge.uniform p.val
  complete := Bridge.complete p.val
  orbit := orbit E
  divisible := divisible E p
  first := first (grid E p)

theorem residual_action (g : GQ) (x : Leaf p) :
    act E g ((data E p).first x).val =
      ((data E p).first ((rep E p).bar.rho g *ᵥ x)).val :=
  (grid E p).residue_action g x

end ECPoints.Tate
#print axioms ECPoints.Tate.data
#print axioms ECPoints.Tate.residual_action
