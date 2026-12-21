import Bridge.PowerExposure

/-!
# Transport of entire exposure trees along embeddings of finite samples
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree
open Filter Finset
open scoped Topology Classical


open ECPoints.Drift
variable {Ω X : Type} (f : Ω ↪ X)
    {r : Ω → ℕ} {R : X → ℕ} {good : X → Prop} {t : List ℚ} {h : ℕ}
    {s : Finset Ω}

theorem transport (same : ∀ x, r x = R (f x))
    (tree : Exposure r (fun x => good (f x)) t h s) :
    Exposure R good t h (s.map f) := by
  induction tree with
  | finish last =>
    apply Exposure.finish
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact ⟨(last y hy).1,(same y).symm.trans (last y hy).2⟩
  | drop bad =>
    apply Exposure.drop
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact bad y hy
  | mix dis _ _ ih jh =>
    rw [map_disjUnion]
    exact .mix _ ih jh
  | step dis rest lo hi test _ _ _ ih jh kh =>
    rw [map_disjUnion]
    simp only [map_disjUnion _ _ dis ((disjoint_map f).mpr dis)]
    refine .step _ _ ?_ ?_ ?_ ih jh kh
    · simpa only [share,mass,card_disjUnion,card_map] using lo
    · simpa only [share,mass,card_disjUnion,card_map] using hi
    · simpa only [share,mass,card_map] using test

theorem transport_set {a : Finset X} {u : ↥a → ℕ}
    (same : ∀ x, u x = R x.val)
    (tree : Exposure u (fun x => good x.val) t h univ) : Exposure R good t h a := by
  let e : ↥a ↪ X := Function.Embedding.subtype (· ∈ a)
  have eq : univ.map e = a := by
    ext x
    simp [e]
  exact eq ▸ transport e (good := good) (R := R) same tree

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.transport
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.transport_set
