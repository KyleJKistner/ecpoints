import MRField.IndependentLabels

/-! # The residual space contains all coboundaries, even for independent labels -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace MRField.Ambient
open SAV Isogeny Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime]
  (N : Candidates A p a l)

theorem first_action {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {ρ : DiscreteAction G M} (T : Family ρ p a l)
    {x : T.Space} (hx : T.parameter x = 0) (g : G) (t : Indices p a) :
    T.action.act (g,t) x = (specialize T 1 (one_lc _ _ _)).action.act g x := by
  let K := specialize T 1 (one_lc _ _ _)
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective T.C x
  have h : (mixed ρ p a).act (g,t) y =
      (twist (LastStep p a) ρ 1 (one_lc _ _ _)).act g (shift (LastStep p a) M t⁻¹ y) := by
    apply Subtype.ext
    funext i
    change ρ.act g (y.val (t⁻¹ * i)) = ρ.act g (y.val (t⁻¹ * ((1 : Indices p a)⁻¹ * i)))
    rw [inv_one,one_mul]
  have he := K.rotate_mod (x := y) hx t⁻¹
  change T.q ((mixed ρ p a).act (g,t) y) = K.action.act g (K.q y)
  rw [h]
  exact congrArg (K.action.act g) he

variable (H : Block N) (θ : Labels k p a) (s : Finset Marked)

theorem all_boundaries {x : N.Space} (hx : x ∈ H.H) :
    (neutral N).action.boundary x ∈ space N H θ s := by
  have hm (g : GK k) : (neutral N).action.boundary x g ∈ H.H :=
    H.H.sub_mem (H.stable g hx) hx
  have h0 : N.parameter x = 0 := H.killed hx
  refine ⟨(neutral N).action.boundary_crossed x,hm,?_,?_⟩
  · intro v _
    refine ⟨⟨x,level.mono N.parameter (Nat.succ_le_succ (Nat.zero_le _)) ?_,?_⟩,fun g => hm g.val⟩
    · rw [level.one]
      exact h0
    funext g
    exact congrArg (· - x) (first_action N h0 g.val (θ v g.val))
  intro v hv _ t ht
  exact sub_eq_zero.mpr (block_unramified N H v hv t ht x hx)

end MRField.Ambient
#print axioms MRField.Ambient.all_boundaries
