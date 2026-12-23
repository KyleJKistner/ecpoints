import MRField.FirstVariation
import MRField.AllBoundaries

/-! # The split local condition contains every residual value on a ramified generator -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace MRField.Ambient
open SAV Isogeny Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime]
  (N : Candidates A p a l)
variable (H : Block N) (θ : Labels k p a) (v : Marked)

def splitTwo :=
  ∀ g ∈ groupAt k v, ∀ x ∈ level N.parameter 2, N.action.act (g,1) x = x

def primitiveAt (k : Type) [Field k] [NumberField k] (θ : Labels k p a) (v : Marked) :=
  ∃ t ∈ quietAt k v, θ v t = (generator (p^(a+1)))⁻¹

theorem split_one (hs : splitTwo N v) (g : SAV.GK k) (hg : g ∈ groupAt k v)
    (x : H.H) : (neutral N).action.act g x.val = x.val := by
  have hx : x.val ∈ level N.parameter 2 :=
    level.mono N.parameter (show 1 ≤ 2 by decide) (by rw [level.one]; exact H.killed x.prop)
  exact hs g hg _ hx

theorem split_graph (hs : splitTwo N v) (hθ : primitiveAt k θ v) (x : H.H) :
    ∃ f ∈ cut N H θ v, (∀ g, ∃ n : ℕ, f g = n • x.val) ∧
      ∃ t : groupAt k v, t.val ∈ quietAt k v ∧ f t = x.val := by
  obtain ⟨y,hy⟩ := N.param_surj (delta_surj p a A) x.val
  have hy' : y ∈ level N.parameter 2 := (second N y).mpr (by rw [hy]; exact H.killed x.prop)
  let f := graph N (groupAt k v) (θ v) y
  have he (g : groupAt k v) : ∃ n : ℕ, f g = n • x.val := by
    obtain ⟨n,hn⟩ := split_variation N g.val y hy' (hs _ g.prop y hy') (θ v g.val)
    rw [hy] at hn
    exact ⟨n,hn⟩
  refine ⟨f,⟨⟨y,level.mono _ (Nat.succ_le_succ (Coeff.e_pos p a)) hy',rfl⟩,?_⟩,he,?_⟩
  · intro g
    obtain ⟨n,hn⟩ := he g
    rw [hn]
    exact H.H.nsmul_mem x.prop n
  obtain ⟨g,hg,hθ⟩ := hθ
  have h : g ∈ groupAt k v := contained v.2 k hg
  refine ⟨⟨g,h⟩,hg,?_⟩
  change N.action.boundary y (g,θ v g) = x.val
  rw [hθ,split_generator N g y (hs g h y hy'),hy]

end MRField.Ambient
#print axioms MRField.Ambient.split_graph
