import Bridge.Probe
import Bridge.CurveJoint

/-!
# Scalar restrictions of continuous H¹ classes

The probes on a stabilizer are honest additive characters. They are
independent of the cocycle representative. The stabilizer index bounds
the required partial splitting degree.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
namespace ECPoints.Probe
open Selmer Selmer.Scalar Selmer.FibreSubgroup ECPoints.ResidualImage
open scoped Classical

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "V" => (ZMod p × ZMod p)

def subgroup (ρ : G →* Plane k) (e : V) : Subgroup G where
  carrier := {g | ρ g e = e ∧ determinant (p := p) (ρ g) = 1}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨hg,hd⟩ ⟨hh,he⟩
    exact ⟨by rw [map_mul,LinearEquiv.mul_apply,hh,hg],by rw [map_mul,map_mul,hd,he,one_mul]⟩
  inv_mem' := by
    rintro g ⟨hg,hd⟩
    refine ⟨?_,by rw [map_inv,map_inv,hd,inv_one]⟩
    rw [map_inv]
    exact (ρ g).symm_apply_eq.mpr hg.symm

theorem index (ρ : G →* Plane k) {e : V} (he : e ≠ 0) :
    (subgroup ρ e).FiniteIndex ∧ (subgroup ρ e).index ≤ (p^2-1)*(p-1) := by
  let H := subgroup ρ e
  choose r hr using (QuotientGroup.mk_surjective (s := H))
  let Y (a : G ⧸ H) : {v : V // v ≠ 0} × kˣ :=
    (⟨ρ (r a) e,by exact (ρ (r a)).map_ne_zero_iff.mpr he⟩,
      determinant (p := p) (ρ (r a)))
  have hi : Function.Injective Y := by
    intro a b h
    have hv : ρ (r a) e = ρ (r b) e := congrArg (fun t => t.1.val) h
    have hd : determinant (p := p) (ρ (r a)) = determinant (p := p) (ρ (r b)) :=
      congrArg Prod.snd h
    rw [← hr a,← hr b]
    apply QuotientGroup.eq.mpr
    change ρ _ e = e ∧ determinant (p := p) (ρ _) = 1
    rw [map_mul,map_inv,LinearEquiv.mul_apply,← hv,map_mul,map_inv,← hd,inv_mul_cancel]
    exact ⟨(ρ (r a)).symm_apply_apply _,rfl⟩
  have : Finite (G ⧸ H) := Finite.of_injective Y hi
  refine ⟨Subgroup.finiteIndex_of_finite_quotient,?_⟩
  rw [Subgroup.index_eq_card]
  apply le_trans (Nat.card_le_card_of_injective Y hi)
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_subtype_compl (· = (0 : V)),
    Fintype.card_subtype_eq,
    Fintype.card_prod,Fintype.card_units,ZMod.card,sq]

variable {W : Type*} [AddCommGroup W] [Module (ZMod p) W]

def form (e : V) : V →ₗ[k] k where
  toFun v := bracket v e
  map_add' x y := by simp [bracket]; ring
  map_smul' a x := by simp [bracket]; ring

/-- A coordinate system for a two-dimensional action. -/
structure Frame (L : G →* Module.End (ZMod p) W) where
  b : W ≃ₗ[k] V
  ρ : G →* Plane k
  act : ∀ g x, b (L g x) = ρ g (b x)

namespace Frame
variable {L : G →* Module.End (ZMod p) W} (F : Frame L) (N : G → Filter G)

theorem invariant (e : V) (s : subgroup F.ρ e) (x : W) :
    form e (F.b (L s x)) = form e (F.b x) := by
  have he : F.ρ s e = e := s.property.1
  have hd : LinearEquiv.det (F.ρ s) = 1 := s.property.2
  have h := area (F.ρ s) (F.b x) e
  rw [he,hd,Units.val_one,one_mul] at h
  rw [F.act]
  exact h

def scalar (e : V) (s : subgroup F.ρ e) : H1 L N →ₗ[k] k :=
  (boundaries L N).liftQ
    ((form e).comp (F.b.toLinearMap.comp
      ((LinearMap.proj s.val).comp (cycles L N).subtype))) (by
        rintro z ⟨w,hw⟩
        change form e (F.b (z.val s)) = 0
        change Bar.d0 L w = z.val at hw
        rw [← hw,Bar.d0,map_sub,map_sub,F.invariant,sub_self])

theorem scalar_mk (e : V) (s : subgroup F.ρ e) (z : cycles L N) :
    F.scalar N e s ((boundaries L N).mkQ z) = bracket (F.b (z.val s)) e := rfl

theorem scalar_mul (e : V) (s t : subgroup F.ρ e) (c : H1 L N) :
    F.scalar N e (s*t) c = F.scalar N e s c + F.scalar N e t c := by
  obtain ⟨z,rfl⟩ := (boundaries L N).mkQ_surjective c
  change form e (F.b (z.val (s.val*t.val))) = form e (F.b (z.val s)) + form e (F.b (z.val t))
  rw [Curve.cycle_mul ⟨p,Fact.out⟩,map_add,map_add,F.invariant]

def readings (e : V) : H1 L N →ₗ[k] (subgroup F.ρ e → k) :=
  LinearMap.pi (F.scalar N e)

theorem sufficient :
    ∃ e f : V, bracket e f = 1 ∧
      Function.Injective ((F.readings N e).prod (F.readings N f)) := by
  obtain ⟨e,f,ef,h⟩ := detect F.ρ
  refine ⟨e,f,ef,?_⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  obtain ⟨z,rfl⟩ := (boundaries L N).mkQ_surjective c
  have hz (g j : G) : F.b (z.val (g*j)) = F.b (z.val g) + F.ρ g (F.b (z.val j)) := by
    rw [Curve.cycle_mul ⟨p,Fact.out⟩,map_add,F.act]
  have zero (v : V) (hv : F.readings N v ((boundaries L N).mkQ z) = 0) :
      Vanish F.ρ (fun g => F.b (z.val g)) v :=
    fun g hg hd => congrFun hv ⟨g,hg,hd⟩
  obtain ⟨v,hv⟩ := h _ hz (zero e (congrArg Prod.fst hc)) (zero f (congrArg Prod.snd hc))
  apply (class_zero z).mpr
  refine ⟨F.b.symm v,?_⟩
  funext g
  apply F.b.injective
  rw [Bar.d0,map_sub,F.act,F.b.apply_symm_apply,hv]

end Frame
end ECPoints.Probe
#print axioms ECPoints.Probe.index
#print axioms ECPoints.Probe.Frame.sufficient
