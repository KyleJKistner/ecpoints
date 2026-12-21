import Selmer.ConstantPositive
/-!
# One baseline determines all local cochain diagrams

The switch character is trivial on every retained decomposition group
with a nonzero positive complex. There is no assumption on its values
at the silent places.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing
open Matrix Normalize Boundary ContinuousFibre Primitive ConstantPositive

variable {R G Γ I S : Type*} [CommRing R] [CommGroup G] [Fintype G] [DecidableEq G]
  [Group Γ] [Fintype I] [DecidableEq I]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {a : Γ →* Matrix I I R} {ν : Γ →* G}

abbrev embed (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] :
    (I → R) →+ (I → GroupRing R G) :=
  (mapVector (scalar G)).toAddMonoidHom

omit [Fintype I] [DecidableEq I] in
theorem eval_embed (χ : G →* R) (x : I → R) : vector χ (embed G x) = x :=
  funext fun i => eval_scalar χ (x i)

theorem embed_action (g : Γ) (h : ν g = 1) (x : I → R) :
    embed G (specialized a ν 1 g x) = universal a ν g (embed G x) := by
  change (scalar G) ∘ ((1 : R) • (a g *ᵥ x)) =
    gen R (ν g) • ((a g).map (scalar G) *ᵥ ((scalar G) ∘ x))
  rw [h,map_one,one_smul,one_smul]
  exact funext (RingHom.map_mulVec (scalar G) (a g) x)

structure FixedDiagram (A : Sites Γ S) (N : Γ → Filter Γ)
    (O : ∀ v, A.D v → Filter (A.D v)) (a : Γ →* Matrix I I R) (ν : Γ →* G) where
  base : Diagram A (specialized a ν 1) N O
  continuous : LC₁ N a
  switches : LC₁ N ν
  silent : ∀ v, ¬ (∀ g, ν (A.loc v g) = 1) →
    base.pos v = Positive.silent _ _

namespace FixedDiagram
variable (Q : FixedDiagram A N O a ν) (χ : G →* R)

def source : Diagram A (universal a ν) N O where
  mul := Q.base.mul
  local_mul := Q.base.local_mul
  loc := Q.base.loc
  act := by
    intro g
    apply ((Q.continuous g).and (Q.switches g)).mono
    intro h e
    change a h = a g ∧ ν h = ν g at e
    change gen R (ν h) • differential ((a h).map (scalar G)) =
      gen R (ν g) • differential ((a g).map (scalar G))
    rw [e.1,e.2]
  pos v := positive (embed G) (Q.base.pos v) (by
    by_cases h : ∀ g, ν (A.loc v g) = 1
    · exact Or.inl fun g => embed_action (A.loc v g) (h g)
    · exact Or.inr (Q.silent v h))

omit [Fintype G] [DecidableEq G] in
theorem unchanged (v : S) (h : ∀ g, ν (A.loc v g) = 1) :
    (specialized a ν 1).comp (A.loc v) = (specialized a ν χ).comp (A.loc v) := by
  apply MonoidHom.ext
  intro g
  change (1 : R) • differential (a (A.loc v g)) =
    χ (ν (A.loc v g)) • differential (a (A.loc v g))
  rw [h,map_one]

open Classical in
def fibre : Diagram A (specialized a ν χ) N O where
  mul := Q.base.mul
  local_mul := Q.base.local_mul
  loc := Q.base.loc
  act := by
    intro g
    apply ((Q.continuous g).and (Q.switches g)).mono
    intro h e
    change a h = a g ∧ ν h = ν g at e
    change χ (ν h) • differential (a h) = χ (ν g) • differential (a g)
    rw [e.1,e.2]
  pos v := if h : ∀ g, ν (A.loc v g) = 1 then
    unchanged (a := a) χ v h ▸ Q.base.pos v
    else Positive.silent _ _

omit [Fintype I] [DecidableEq I] in
private theorem pos_transport {D : Type*} [Group D] {M : D → Filter D}
    {L H : D →* Module.End R (I → R)} (P : Positive L M) (e : L = H) :
    HEq P (show Positive H M from e ▸ P) := by subst H; exact HEq.rfl

omit [Fintype G] [DecidableEq G] in
theorem fixed (v : S) (h : ∀ g, ν (A.loc v g) = 1) :
    HEq (Q.base.pos v) ((Q.fibre χ).pos v) := by
  simp only [fibre,dif_pos h]
  exact pos_transport (Q.base.pos v) (unchanged (a := a) χ v h)

omit [Fintype G] [DecidableEq G] in
theorem changed (v : S) (h : ¬ (∀ g, ν (A.loc v g) = 1)) :
    (Q.fibre χ).pos v = Positive.silent _ _ := by
  simp only [fibre,dif_neg h]

omit [Fintype I] [DecidableEq I] in
private theorem same_terms {D : Type*} [Group D] {M : D → Filter D}
    {L H : D →* Module.End R (I → R)} {P : Positive L M} {T : Positive H M}
    (e : L = H) (h : HEq P T) :
    T.u0 = P.u0 ∧ T.u1 = P.u1 ∧ T.u2 = P.u2 ∧ T.u3 = P.u3 := by
  subst H
  have z := eq_of_heq h
  subst T
  exact ⟨rfl,rfl,rfl,rfl⟩

omit [Fintype G] [DecidableEq G] in
theorem terms (v : S) :
    ((Q.fibre χ).pos v).u0 = (Q.base.pos v).u0 ∧
    ((Q.fibre χ).pos v).u1 = (Q.base.pos v).u1 ∧
    ((Q.fibre χ).pos v).u2 = (Q.base.pos v).u2 ∧
    ((Q.fibre χ).pos v).u3 = (Q.base.pos v).u3 := by
  by_cases h : ∀ g, ν (A.loc v g) = 1
  · exact same_terms (unchanged (a := a) χ v h) (Q.fixed χ v h)
  · rw [Q.changed χ v h,Q.silent v h]
    exact ⟨rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 1800000 in
theorem matching : Matching a ν χ Q.source (Q.fibre χ) where
  zero v y := by
    rw [(Q.terms χ v).1]
    exact ConstantPositive.image (eval_surjective χ) (embed (I := I) (R := R) G) (vector χ)
      (fun _ _ => (mapVector (ι := I) (eval χ)).map_smulₛₗ _ _) (eval_embed χ) (Q.base.pos v).u0 y
  one v y := by
    rw [(Q.terms χ v).2.1]
    exact ConstantPositive.image (eval_surjective χ) ((embed (I := I) (R := R) G).compLeft (A.D v)) ((vector (I := I) χ).compLeft (A.D v))
      (fun b x => funext fun g => (mapVector (ι := I) (eval χ)).map_smulₛₗ b (x g))
      (fun x => funext fun g => eval_embed χ (x g)) (Q.base.pos v).u1 y
  two v y := by
    rw [(Q.terms χ v).2.2.1]
    exact ConstantPositive.image (eval_surjective χ) (((embed (I := I) (R := R) G).compLeft (A.D v)).compLeft (A.D v))
      (((vector (I := I) χ).compLeft (A.D v)).compLeft (A.D v))
      (fun b x => funext fun g => funext fun h => (mapVector (ι := I) (eval χ)).map_smulₛₗ b (x g h))
      (fun x => funext fun g => funext fun h => eval_embed χ (x g h)) (Q.base.pos v).u2 y

end FixedDiagram
end Selmer.SwitchRing

#print axioms Selmer.SwitchRing.FixedDiagram.source
#print axioms Selmer.SwitchRing.FixedDiagram.fibre
#print axioms Selmer.SwitchRing.FixedDiagram.matching
