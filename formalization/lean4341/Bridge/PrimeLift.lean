import Bridge.PrimeIntegral

/-!
# Lifting two-cocycles through a single extra digit

Only residual degree-three vanishing is used. The lift agrees pointwise
with the prescribed lower-level cycle, preserving the normalization.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ECPoints.Global.Prime
open Selmer Primitive Boundary Filter ContinuousFibre ScalarRealization.Compact ArithInv

section
variable {Γ R B k : Type*} [Group Γ] [CommRing R] [CommRing B] [Field k]
  {θ : R →+* k} {t : R} {N : Γ → Filter Γ}
  {ω : Γ →* R} {χ : Γ →* k} {η : Γ →* B}

/-- Lift through a principal kernel annihilated by the residue ideal. -/
theorem lift_one (D : Step θ t) (char : ∀ g, θ (ω g) = χ g)
    (mul : MulCont N) (lc : LC₁ N ω) (van : Vanishing χ N)
    (ψ : R →+* B) (onto : Function.Surjective ψ) (eq : ∀ g, ψ (ω g) = η g)
    (w : R) (kill : w * t = 0) (zero : ψ w = 0)
    (ker : ∀ x, ψ x = 0 → ∃ y, x = w * y)
    (z : MixedTrace.cycles η N) :
    ∃ a : MixedTrace.cycles ω N, ∀ g h, ψ (a.val g h) = z.val g h := by
  classical
  choose f hf using onto
  let a := fun g h => f (z.val g h)
  have ha : LC₂ N a := lc₂_map f z.property.1
  have red : (fun g h => ψ (a g h)) = z.val := funext fun _ => funext fun _ => hf _
  have dz : d₂ η z.val = 0 := z.property.2
  let div := fun x => if h : ψ x = 0 then (ker x h).choose else 0
  let c := fun g h i => div (d₂ ω a g h i)
  have hc : LC₃ N c := lc₃_map div (lc_d₂ mul lc ha)
  have dc : d₂ ω a = w • c := by
    funext g h i
    have hz : ψ (d₂ ω a g h i) = 0 := by
      have u : ψ (d₂ ω a g h i) = d₂ η (fun x y => ψ (a x y)) g h i := by
        simp only [d₂,map_sub,map_add,map_mul,eq]
      rw [u,red,dz]
      rfl
    change _ = w * div _
    unfold div
    rw [dite_eq_left hz]
    exact (ker _ hz).choose_spec
  by_cases nw : w = 0
  · rw [nw,zero_smul] at dc
    exact ⟨⟨a,ha,dc⟩,fun _ _ => hf _⟩
  obtain ⟨b,hb,db⟩ := van _ (lc₃_map θ hc) (divided_closed D char _ nw a c dc)
  let u := fun g h => D.lift (b g h)
  have hu : LC₂ N u := lc₂_map D.lift hb
  have du : (fun g h => θ (u g h)) = b := funext fun _ => funext fun _ => D.reduced _
  refine ⟨⟨a - w • u,(c2 R R N).sub_mem ha ((c2 R R N).smul_mem _ hu),?_⟩,?_⟩
  · change MixedTrace.differential ω (a - w • u) = 0
    rw [map_sub,map_smul]
    change d₂ ω a - w • d₂ ω u = 0
    rw [dc,← smul_sub]
    funext g h i
    change w * (c g h i - d₂ ω u g h i) = 0
    obtain ⟨v,hv⟩ := D.ker (c g h i - d₂ ω u g h i)
      (by rw [map_sub,← red_d₂ char u,du,db,sub_self])
    rw [hv,← mul_assoc,kill,zero_mul]
  · intro g h
    change ψ (a g h - w * u g h) = _
    rw [map_sub,map_mul,zero,zero_mul,sub_zero]
    exact hf _

end

end ECPoints.Global.Prime
#print axioms ECPoints.Global.Prime.lift_one
