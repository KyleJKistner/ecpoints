import Bridge.UnramifiedPlace

/-!
# Unramified positive condition and vanishing of its cup

Lift an unramified cocycle to the extension by the Tate line used in
`Bridge.LocalCup`. Its prescribed Frobenius value is inertia-fixed even
for a ramified action. The scalar coordinate gives an explicit continuous
primitive. In particular the archive's positive condition can be certified
without a separate cup-vanishing hypothesis.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
namespace ECPoints.Local.Unramified
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open Representation Function Module Filter
open Selmer ResidualRows Primitive Bar Boundary ContinuousFibre
open scoped Topology

open Selmer.ArithDual

section Positive

variable {G k V : Type} [Group G] [TopologicalSpace G] [Field k] [AddCommGroup V] [Module k V]
  {I : Subgroup G} {F : G} {μ : Representation k G V}

/-- A local positive complex with degree zero equal to the inertia-fixed
coefficients, degree one the unramified cocycles, and higher degrees zero. -/
def positive (I : Subgroup G) (lc : IsLocallyConstant μ) : Positive μ (𝓝) where
  u0 := fixed μ I
  u1 := placeCycles μ (𝓝) ⊓ vanishing k V I
  u2 := ⊥
  u3 := ⊥
  lc1 _ h := h.1.1
  lc2 z hz := by rw [show z = 0 from hz]; exact (c2 k V (𝓝)).zero_mem
  lc3 z hz := by rw [show z = 0 from hz]; exact (c3 k V (𝓝)).zero_mem
  low v hv := ⟨(principal lc v).property, fun i hi =>
    sub_eq_zero.mpr ((mem_fixed _).mp hv i hi)⟩
  mid _ hx := hx.1.2
  high z hz := by
    rw [show z = 0 from hz, Submodule.mem_bot]
    funext g h j
    simp [d2]

theorem positive_image (I : Subgroup G) (lc : IsLocallyConstant μ) :
    placeImage μ (𝓝) (positive I lc).u1 = classes μ I := by
  ext x
  rw [mem_classes]
  exact ⟨fun ⟨a,h,e⟩ => ⟨a,h.2,e⟩, fun ⟨a,h,e⟩ => ⟨a,⟨a.property,h⟩,e⟩⟩

end Positive

section Cup
variable {p : ℕ} [Fact p.Prime] {G V : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [AddCommGroup V] [Module (ZMod p) V] [Finite V]
  {I : Subgroup G} {F : G} {μ : Representation (ZMod p) G V}
  (D : Degree I F) (b : LocalCup.TateTarget p G)
  (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V)
  (sim : ∀ g x y, B (μ g x) (μ g y) = b.T g (B x y))
  (lc : IsLocallyConstant μ)
local notation "k" => ZMod p

include D b sim lc in
theorem primitive (x y : cycles μ I) :
    ∃ a : G → k, IsLocallyConstant a ∧ (∀ i ∈ I, a i = 0) ∧ a F = 0 ∧
      ∀ g h, b.T g (a h) - a (g*h) + a g = B (x.val.val g) (μ g (y.val.val h)) := by
  let z : Z μ := ⟨x.val.val, by rw [← LocalCup.cycles_eq]; exact x.val.property⟩
  let ν := LocalCup.extension b B sim z
  have hν : IsLocallyConstant ν := (LocalCup.seq b B sim lc z).lc
  let v : fixed ν I := ⟨(0,y.val.val F), (mem_fixed _).mpr fun i hi => by
    refine Prod.ext ?_ ((mem_fixed _).mp (value_fixed D y F) i hi)
    change b.T i 0 + B (x.val.val i) (μ i (y.val.val F)) = 0
    rw [map_zero, vanishes x i hi, map_zero, LinearMap.zero_apply, zero_add]⟩
  obtain ⟨w,hw⟩ := evaluate_surjective D hν v
  have hwF : w.val.val F = (0,y.val.val F) := congrArg Subtype.val hw
  have lw : IsLocallyConstant w.val.val :=
    (IsLocallyConstant.iff_eventually_eq _).mpr w.val.property.1
  let y' : cycles μ I := ⟨⟨fun g => (w.val.val g).2,
    (IsLocallyConstant.iff_eventually_eq _).mp (lw.comp Prod.snd), by
      funext g h
      change μ g (w.val.val h).2 - (w.val.val (g*h)).2 + (w.val.val g).2 = 0
      have he : (w.val.val (g*h)).2 = μ g (w.val.val h).2 + (w.val.val g).2 :=
        congrArg Prod.snd (cocycle w g h)
      rw [he]
      abel⟩,fun i hi => congrArg Prod.snd (vanishes w i hi)⟩
  have hy : y' = y := evaluate_injective D μ (Subtype.ext (congrArg Prod.snd hwF))
  have hy' (h : G) : (w.val.val h).2 = y.val.val h :=
    congrArg (fun u : cycles μ I => u.val.val h) hy
  refine ⟨fun g => -(w.val.val g).1,lw.comp (fun u => -u.1),?_,?_,?_⟩
  · intro i hi
    dsimp only
    rw [vanishes w i hi]
    exact neg_zero
  · dsimp only
    rw [hwF]
    exact neg_zero
  · intro g h
    have he : (w.val.val (g*h)).1 = b.T g (w.val.val h).1 +
        B (x.val.val g) (μ g (w.val.val h).2) + (w.val.val g).1 :=
      congrArg Prod.fst (cocycle w g h)
    dsimp only
    rw [he,hy',map_neg]
    abel


variable [StarRing (ZMod p)] {f : Translation.Form (ZMod p) V} {χ : G →* ZMod p}

include D b sim in
/-- No inertia-triviality hypothesis on `μ` or `χ` is required. -/
theorem positive_good (pair : ∀ x y, B x y = f.pair x y)
    (agree : ∀ g, χ g = (b.w g).val) :
    (positive I lc).Good f χ := by
  refine Or.inr ⟨rfl,?_⟩
  intro a ha c hc
  let x : cycles μ I := ⟨⟨a,ha.1⟩,ha.2⟩
  let y : cycles μ I := ⟨⟨c,hc.1⟩,hc.2⟩
  obtain ⟨s,ls,_,_,e⟩ := primitive D b B sim lc x y
  refine ⟨s,(IsLocallyConstant.iff_eventually_eq _).mp ls,?_⟩
  funext g h
  rw [s1,cup11,agree,← pair]
  exact e g h
end Cup

#print axioms positive_image
#print axioms primitive
#print axioms positive_good
end ECPoints.Local.Unramified
