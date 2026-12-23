import MRField.Release.QACornerDescent
import MRField.Release.Selmer.Primitive

/-!
# One old primitive, chosen before the two test places

The choice depends only on the old support, scalar action and scalar
two-cochain. The proof of existence uses local primitives on the retained
groups and the Selmer local-global principle on their common quotient.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000
namespace QACorner
open MRField.Arch MRChecks.Cochains
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Function Filter Topology Selmer.Primitive
variable {k : Type} [Field k] [NumberField k]
    {M N : Type} [AddCommGroup M] [AddCommGroup N] {p : ℕ}
local notation "G" => SAV.GK k
variable (S : Set (FinPlace (number k))) [DistribMulAction (SAV.GK k) (ZMod p)]

def canonical (w : G → G → ZMod p) := MRChecks.Primitive.pick (Descends S) w

variable {I : Type} (V : Places I (GKS S) (𝓝))
    (τ : ∀ v, V.D v →* SAV.GK k) (χ : GKS S →* ZMod p)
    (loc : ∀ v g, restrictGroup S (τ v g) = V.loc v g)
    (act : ∀ (g : SAV.GK k) (x : ZMod p), g • x = χ (restrictGroup S g) * x)
    (inj : InjectiveH₂ V χ)

def LocalSolvable (w : G → G → ZMod p) :=
  ∀ v : I, ∃ z : V.D v → ZMod p, LC₁ (V.M v) z ∧
    d₁ (χ.comp (V.loc v)) z = fun g t => w (τ v g) (τ v t)

include loc act inj in
theorem pull_primitive {w : G → G → ZMod p} (closed : ∀ g t u, d2 w g t u = 0)
    (down : ∃ a : GKS S → GKS S → ZMod p, IsLocallyConstant (uncurry a) ∧
      ∀ g t, a (restrictGroup S g) (restrictGroup S t) = w g t)
    (zero : LocalSolvable S V τ χ w) :
    MRChecks.Primitive.Solves (Descends S) w (canonical S w) := by
  obtain ⟨a,la,ea⟩ := down
  have lc : LC₂ (𝓝) a := by
    intro g t
    obtain ⟨U,hU,W,hW,e⟩ := mem_nhds_prod_iff.mp (la.eventually_eq (g,t))
    exact ⟨U,hU,W,hW,fun x hx y hy => @e (x,y) ⟨hx,hy⟩⟩
  have cy : Selmer.Boundary.d₂ χ a = 0 := by
    funext i j l
    obtain ⟨g,rfl⟩ := restrictGroup_onto S i
    obtain ⟨t,rfl⟩ := restrictGroup_onto S j
    obtain ⟨u,rfl⟩ := restrictGroup_onto S l
    rw [Selmer.Boundary.d₂,← map_mul,← map_mul,ea,ea,ea,ea,← act]
    exact closed g t u
  obtain ⟨b,lb,eb⟩ := inj a lc cy (by
    intro v
    obtain ⟨z,lz,ez⟩ := zero v
    refine ⟨z,lz,?_⟩
    rw [ez]
    funext g t
    exact (ea (τ v g) (τ v t)).symm.trans (by rw [loc,loc]))
  apply MRChecks.Primitive.solves
  refine ⟨b ∘ restrictGroup S,⟨b,(IsLocallyConstant.iff_eventually_eq _).mpr lb,fun _ => rfl⟩,?_⟩
  intro g t
  rw [d1,comp_apply,comp_apply,comp_apply,act,map_mul,← ea,← eb]
  rfl

variable [DistribMulAction (SAV.GK k) M] [DistribMulAction (SAV.GK k) N]
    (B : M →+ N →+ ZMod p) {x : SAV.GK k → M} {y : SAV.GK k → N}

include loc act inj in
theorem old_primitive (eq : Equivariant G B)
    (cx : Crossed x) (cy : Crossed y) (lx : IsLocallyConstant x) (ly : IsLocallyConstant y)
    (qx : Quiet S x) (qy : Quiet S y) (zero : LocalSolvable S V τ χ (cup B x y)) :
    MRChecks.Primitive.Solves (Descends S) (cup B x y) (canonical S (cup B x y)) :=
  pull_primitive S V τ χ loc act inj (MRChecks.Primitive.closed B eq x y cx cy)
    (cup_descend S B cy (descend S cx lx qx) (descend S cy ly qy)) zero

theorem normalized {b : G → ZMod p} (cx : Crossed x)
    (sol : MRChecks.Primitive.Solves (Descends S) (cup B x y) b) :
    b 1 = 0 ∧ Quiet S b := by
  have one : x 1 = 0 := by
    have e := cx 1 1
    rw [one_mul,one_smul] at e
    exact add_left_cancel (show x 1 + x 1 = x 1 + 0 by rw [← e,add_zero])
  have hb := sol.2 1 1
  rw [d1,one_smul,one_mul,sub_self,zero_add,cup,one,map_zero,AddMonoidHom.zero_apply] at hb
  exact ⟨hb,Descends.quiet S sol.1 hb⟩

end QACorner
#print axioms QACorner.pull_primitive
#print axioms QACorner.old_primitive
#print axioms QACorner.normalized
