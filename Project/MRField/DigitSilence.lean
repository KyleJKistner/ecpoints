import MRField.DigitLocal
import MRField.ActualSupport
import MRField.Release.QAInterpDetection

/-! # Detecting vanishing at good places in the changed lattice -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 6500
namespace MRField.ChangeLattice
open Ambient Orbit Isogeny QAInterp MRChecks.Power SAV
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
    {p t b : ℕ} [Fact p.Prime] (N : Candidates A p t b)
local notation "ϖ" => Coeff.pi p t
local notation "R" => Coeff.O p t
local notation "M" => Trace A p t
local notation "Δ" => delta p t (Geom A)
local notation "Y" => Points p t (Geom A)
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Local
local notation "P" => carrier N
variable {φ : GK k →* Indices p t} (hc : IsLocallyConstant φ)
local notation "W" => Change.model A φ hc


abbrev atSite (B : Marks k) (w : Site k) : Marked := ⟨w.resPrime,B.emb w⟩

theorem atSite_spec (B : Marks k) (w : Site k) : site k (atSite B w) = w :=
  B.above w

theorem in_dec (B : Marks k) (w : Site k) : groupAt k (atSite B w) = dec B w := by
  ext g
  constructor
  · rintro ⟨u,hu,rfl⟩
    change Arch.group k ((Arch.group k).symm u) ∈ decompAt (Arch.number k) (B.emb w)
    rwa [MulEquiv.apply_symm_apply]
  exact fun h => ⟨_,h,(Arch.group k).symm_apply_apply g⟩

theorem silent {B : Marks k} {w : Site k} {z : GK k → N.Space}
    (hz : (neutral N).action.crossed z) (kill : ∀ g, N.parameter (z g) = 0)
    (det : DetectsInertia B w) (safe : Ambient.Good A p w.resPrime)
    (mark : z (B.τ w) = 0) : ∀ g ∈ quietAt k (atSite B w), z g = 0 := by
  apply det (zeroGroup hz) (open_zeroGroup hz) p safe.2 _ mark
  intro g hg
  exact (crossed_pow hz (fun x => neutral_unramified N (atSite B w) safe g hg _ (kill x)) p).trans
    ((neutral N).killed_first (kill g))

theorem quiet_boundary (v : Marked) (good : Ambient.Good A p v.1)
    (quiet : quietAt k v ≤ φ.ker) {z : GK k → P} (w : Y)
    (he : ∀ g ∈ groupAt k v, (z g).val.val (b+1) = (W).boundary w g) :
    ∀ g ∈ quietAt k v, digit N (z g) = 0 := by
  intro g hg
  have ht := he g (contained v.2 k hg)
  have hk : (p^(b+1)) • (W).boundary w g = 0 := by
    rw [← ht]
    apply (ramified p t (pointAction A k) φ hc).killed
    suffices ∀ n : ℕ, (Δ^n) ((z g).val.val n) = 0 from this _
    intro n
    induction n with
    | zero => rw [pow_zero]; exact (z g).val.prop.1
    | succ n ih => rw [pow_succ Δ,end_mul,← pi_smul,(z g).val.prop.2,ih]
  have eq : φ g = 1 := quiet hg
  have hz : (W).boundary w g = 0 := by
    apply Subtype.ext
    funext i
    have e := congrFun (congrArg Subtype.val hk) i
    change (p^(b+1)) • ((pointAction A k).act g (w.val ((φ g)⁻¹ * i)) - w.val i) = 0 at e
    change (pointAction A k).act g (w.val ((φ g)⁻¹ * i)) - w.val i = 0
    rw [eq,inv_one,one_mul] at e ⊢
    exact sub_eq_zero.mpr (on_inertia v.2 good g hg _ _ e)
  exact (congrArg N.q (ht.trans hz)).trans N.q.map_zero

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.silent
#print axioms MRField.ChangeLattice.quiet_boundary
