import Bridge.TracedImage

/-!
# Recover scalar exactness from a Tate summand

Lift each scalar local class along an eigenvector. Every fixed-vector
test becomes a constant multiple of the scalar sum. A fixed vector
pairing to one with the eigenvector supplies the global projection.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7400

namespace ECPoints.Global.Obstruction
open Selmer Primitive Boundary ContinuousFibre ContinuousTail ScalarRealization
open OAI.NumberTheory.Transcendence Arith Modularity.Def.LocalEP
open Function Module Representation
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {Γ V S : Type} [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup V] [Module (ZMod p) V]
  {A : Sites Γ S} [∀ v, TopologicalSpace (A.D v)]
  {μ : Representation (ZMod p) Γ V} {χ : Γ →* ZMod p}
local notation "k" => ZMod p

def upCycle (j : V) (eigen : ∀ g, μ g j = χ g • j)
    (z : ScalarRealization.cycles χ (𝓝)) : LocalCoh.Z2 μ :=
  ⟨fun g h => z.val g h • j,by
    obtain ⟨hz,hd⟩ := mem_cycles.mp z.property
    refine ⟨((LocalCup.lc_iff _).mp hz).comp (· • j),fun g h i => ?_⟩
    have he := congrFun (congrFun (congrFun hd g) h) i
    simp only [d₂,Pi.zero_apply,sub_add_eq_add_sub,sub_sub,sub_eq_zero] at he
    simp only [map_smul,eigen,smul_smul,mul_comm (z.val h i),← add_smul,he]⟩

variable (G : Diagram A μ (𝓝) (fun _ => 𝓝))
  (H : Conditions χ (𝓝)) (K : ∀ v, Conditions (χ.comp (A.loc v)) (𝓝))
  (I : ∀ v, (K v).H2 →ₗ[ZMod p] ZMod p)
  (b : ∀ v, LocalCup.TateTarget p (A.D v))
  (agree : ∀ v g, χ (A.loc v g) = ((b v).w g).val)
  (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V)
  (sim : ∀ g x y, B (μ g x) (μ g y) = χ g * B x y)
  (j : V) (eigen : ∀ g, μ g j = χ g • j)

def upAt (v : S) (z : ScalarRealization.cycles (χ.comp (A.loc v)) (𝓝)) : LocalH2 G v :=
  (Local.Tail.comparison (G.local_mul v) (G.action v)).symm
    (LocalCoh.cls (μ.comp (A.loc v)) (upCycle j (fun g => eigen (A.loc v g)) z))

theorem eval_up (v : S) (z : ScalarRealization.cycles (χ.comp (A.loc v)) (𝓝))
    (x : Fixed μ) :
    localTest G K I b agree (fixed B) (fixed_equiv B sim) v x (upAt G j eigen v z) =
      B x.val j * I v ((K v).cls z) := by
  let c := LocalCup.comparison (b v) (K v) (agree v)
  let t := Local.Tail.comparison (G.local_mul v) (G.action v)
  let a := localHom b agree (fixed B) (fixed_equiv B sim) v x
  change I v (c.symm (hm a (t (t.symm _)))) = _
  rw [LinearEquiv.apply_symm_apply,hm_cls,← smul_eq_mul,← map_smul,← map_smul]
  apply congrArg (I v)
  apply (LinearEquiv.symm_apply_eq c).mpr
  apply congrArg (LocalCoh.cls (b v).T)
  apply Subtype.ext
  funext g h
  change B x.val (z.val g h • j) = B x.val j * z.val g h
  rw [map_smul,smul_eq_mul,mul_comm]

variable [Fintype S]

open ContinuousTail.Extension in
include eigen in
theorem scalar_exact (hi : ∀ v, Injective (I v))
    (image : ∀ a, a ∈ LinearMap.range (restrictionH2 G) ↔
      ∀ x, test G K I b agree (fixed B) (fixed_equiv B sim) x a = 0)
    (x : Fixed μ) (one : B x.val j = 1) :
    ScalarRealization.Compact.Exact H K G.loc I := by
  intro y hy
  choose z hz using fun v => (K v).cls_surjective (y v)
  let β := fun v => upAt G j eigen v (z v)
  have m : β ∈ LinearMap.range (restrictionH2 G) := by
    apply (image _).mpr
    intro t
    change ∑ v, localTest G K I b agree (fixed B) (fixed_equiv B sim) v t
      (upAt G j eigen v (z v)) = 0
    refine Eq.trans (b := ∑ v, B t.val j * I v (y v)) (Finset.sum_congr rfl ?_) ?_
    · intro v _
      exact (eval_up G K I b agree B sim j eigen v (z v) t).trans (by rw [hz v])
    · rw [← Finset.mul_sum,hy,mul_zero]
  obtain ⟨a,ea⟩ := m
  obtain ⟨c,rfl⟩ := ArithDual.cls_surjective (globalD G 1) (globalD G 2) a
  refine ⟨H.cls (evaluatedCycle (fixed B x) (fixed_equiv B sim x)
    (Local.Tail.cycles G.mul G.act c)),fun v => hi v ?_⟩
  rw [← localTest_res G H K I b agree (fixed B) (fixed_equiv B sim) v x c,ea]
  exact (eval_up G K I b agree B sim j eigen v (z v) x).trans (by rw [one,one_mul,hz])

end ECPoints.Global.Obstruction

#print axioms ECPoints.Global.Obstruction.scalar_exact
