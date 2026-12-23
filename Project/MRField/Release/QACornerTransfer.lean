import MRField.Release.QACornerPush
import MRField.Release.ScoutLatAction

/-!
# Paying once for the change of lattice

Apply the two maps between coefficient groups pointwise to actual
cochains. The local tests on the target are the images of the bounded
source tests. The only extra condition on the return is preservation
of the source tests after a round trip.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace QACorner
open MRField MRField.LiftGap MRScout.Lattice
variable {A G M N : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [AddCommGroup N] {D : AddMonoid.End M} {E : AddMonoid.End N}
    {α : DiscreteAction G M} {β : DiscreteAction G N}

theorem bounded [CompactSpace G] {x : G → M} (lc : IsLocallyConstant x)
    (fall : ∀ y, ∃ n : ℕ, (D^n) y = 0) : ∃ n : ℕ, ∀ g, (D^n) (x g) = 0 := by
  choose depth kill using fall
  obtain ⟨n,hn⟩ := (lc.range_finite.image depth).bddAbove
  exact ⟨n,fun g => level.mono D (hn (Set.mem_image_of_mem depth (Set.mem_range_self g)))
    (show x g ∈ level D (depth (x g)) from kill (x g))⟩

theorem crossed_map (u : M →+ N) (eq : ∀ g y, u (α.act g y) = β.act g (u y))
    {x : G → M} (hx : α.crossed x) : β.crossed (u ∘ x) :=
  ⟨hx.1.comp u,fun g t => by
    simp only [Function.comp_apply,hx.2,map_add,eq]⟩

namespace LocalRule
variable {P : Type} {H : P → Type} (τ : ∀ v, H v → G) (d : ∀ v, LocalRule D (H v))
    (L : α.stable D) {l : ℕ} (s : Scale D E l) (act : Carries s α β)
local notation "fromRules" => (fun i => LocalRule.push (d i) (Scale.out s) (Scale.forward s))

def Preserves (d : LocalRule D A) (R : AddMonoid.End M) :=
  ∀ n (x : A → M), (∀ g, (D^n) (x g) = 0) → x ∈ d.test → R ∘ x ∈ d.test

def reverseMap (ret : ∀ i, (d i).Preserves (s.back.comp s.out)) :
    allowed β τ fromRules →+ allowed α τ d where
  toFun x := ⟨s.back ∘ x.val,crossed_map s.back act.back x.property.1,by
    intro i
    obtain ⟨n,z,hz,k,ez⟩ := ((d i).push_mem s.out s.forward).mp (x.property.2 i)
    have e : s.back ∘ x.val ∘ τ i = (s.back.comp s.out) ∘ z :=
      funext fun g => congrArg s.back (ez g).symm
    exact e.symm ▸ ret i n z k hz⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

def forwardMap [CompactSpace G] (fall : ∀ y, ∃ n : ℕ, (D^n) y = 0) :
    allowed α τ d →+ allowed β τ fromRules where
  toFun x := ⟨s.out ∘ x.val,crossed_map s.out act.out x.property.1,by
    obtain ⟨n,hn⟩ := bounded x.property.1.1 fall
    intro i
    exact ((d i).push_mem s.out s.forward).mpr
      ⟨n,x.val ∘ τ i,x.property.2 i,fun g => hn (τ i g),fun _ => rfl⟩⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

theorem parameter_power (i : ℕ) (x : allowed α τ d) (g : G) :
    ((parameter α τ d L ^ i) x).val g = (D^i) (x.val g) := by
  induction i with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ i ih => rw [pow_succ' (parameter α τ d L),pow_succ' D,end_mul,end_mul,← ih]; rfl

def compare [CompactSpace G] (fall : ∀ y, ∃ n : ℕ, (D^n) y = 0)
    (ret : ∀ i, (d i).Preserves (s.back.comp s.out)) :
    Compare (parameter α τ d L) (parameter β τ fromRules (act.stable L)) l where
  into := reverseMap τ d s act ret
  back := forwardMap τ d s act fall
  fst _ := Subtype.ext (funext fun _ => s.reverse _)
  snd _ := Subtype.ext (funext fun _ => s.forward _)
  recover x := Subtype.ext (funext fun g =>
    (s.turn (x.val g)).trans (parameter_power τ fromRules (act.stable L) l x g).symm)

end LocalRule
end QACorner
#print axioms QACorner.bounded
#print axioms QACorner.LocalRule.reverseMap
#print axioms QACorner.LocalRule.forwardMap
#print axioms QACorner.LocalRule.compare
