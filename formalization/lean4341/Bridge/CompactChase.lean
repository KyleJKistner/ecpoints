import Bridge.CompactRank

/-!
# Compact duality for an extension of a self-dual representation by itself

The quotient of the global localization image is determined by the
coefficient sequence on compact cohomology and surjectivity of the
small connecting map. For the final annihilator argument, factor one
functional through the composite of the quotient and connecting maps.
No explicit comparison of compact connecting adjoints is necessary.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ECPoints.Global.Chase
open Selmer ArithDual Function Module LinearMap

variable {k A M P Q D E : Type*} [Field k]
  [AddCommGroup A] [Module k A] [AddCommGroup M] [Module k M]
  [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
  [AddCommGroup D] [Module k D] [AddCommGroup E] [Module k E]

section Annihilator

variable [FiniteDimensional k P] (p : P →ₗ[k] P →ₗ[k] k)

theorem perfect (hp : Injective p) : Surjective p := by
  let e := dualEquiv k P
  let : Module.Finite k (P →ₗ[k] k) := Module.Finite.equiv e
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.finrank_eq).mp hp

theorem transpose (hp : Injective p) : Injective p.flip := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x e
  by_contra hn
  obtain ⟨f,hf⟩ := Projective.exists_dual_ne_zero k hn
  obtain ⟨y,rfl⟩ := perfect p hp f
  exact hf (LinearMap.congr_fun e y)

/-- A lower bound on the dimension of an isotropic image suffices. -/
theorem maximal (hp : Injective p) (L : Submodule k P)
    (iso : ∀ x ∈ L, ∀ y ∈ L, p x y = 0) (dim : finrank k P ≤ 2 * finrank k L) (v : P) :
    v ∈ L ↔ ∀ x ∈ L, p v x = 0 := by
  let F := p.flip.comp L.subtype
  have hF : Injective F := (transpose p hp).comp Subtype.val_injective
  have h := CompactRank.annihilator L.subtype F hF fun x y => iso _ y.property _ x.property
  rw [Submodule.range_subtype] at h
  have d := h.1
  exact (h.2 (by omega) v).trans
    ⟨fun a x hx => a ⟨x,hx⟩,fun a x => a _ x.property⟩

end Annihilator

variable (α : P →ₗ[k] D) (δ : Q →ₗ[k] E)
  (i : P →ₗ[k] Q) (q : Q →ₗ[k] P) (j : D →ₗ[k] E) (r : E →ₗ[k] D)
  (ci : ∀ x, j (α x) = δ (i x))
  (cq : ∀ y, r (δ y) = α (q y))
  (qi : ∀ x, q (i x) = 0)
  (ex : Exact j r) (onto : Surjective α)

include ci cq qi ex onto in
theorem projected (y : Q) (h : α (q y) = 0) :
    ∃ t, δ t = 0 ∧ q t = q y := by
  obtain ⟨d,hd⟩ := (ex (δ y)).mp ((cq y).trans h)
  obtain ⟨x,rfl⟩ := onto d
  exact ⟨y-i x,by rw [map_sub,← ci,hd,sub_self],by rw [map_sub,qi,sub_zero]⟩

include ci cq qi ex onto in
theorem image :
    (ker δ).map q = ker α ⊓ LinearMap.range q := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have e : δ y = 0 := hy
    exact ⟨show α (q y) = 0 by rw [← cq,e,map_zero],⟨y,rfl⟩⟩
  · rintro ⟨hx,y,rfl⟩
    obtain ⟨t,ht,e⟩ := projected α δ i q j r ci cq qi ex onto y hx
    exact ⟨t,ht,e⟩

variable [FiniteDimensional k P] (p : P →ₗ[k] P →ₗ[k] k) (s : Q →ₗ[k] Q →ₗ[k] k)
  (hp : Injective p) (hs : Injective s)
  (iso : ∀ x ∈ ker α, ∀ y ∈ ker α, p x y = 0)
  (dim : finrank k P ≤ 2 * finrank k (ker α))
  (adj : ∀ x y, s (i x) y = p x (q y))

include hp hs iso dim adj in
theorem reduced (x : P) (kill : ∀ y, α (q y) = 0 → p x (q y) = 0) :
    ∃ v, α v = 0 ∧ i v = i x := by
  obtain ⟨ℓ,hℓ⟩ := ResidualRows.factor (α.comp q) ((p x).comp q) kill
  obtain ⟨v,hv⟩ := perfect p hp (ℓ.comp α)
  refine ⟨v,(maximal p hp (ker α) iso dim v).mpr ?_,hs ?_⟩
  · intro y hy
    rw [hv,LinearMap.comp_apply,mem_ker.mp hy,map_zero]
  · exact LinearMap.ext fun y => by rw [adj,adj,hv]; exact hℓ y

variable (a : A →ₗ[k] P) (m : M →ₗ[k] Q) (u : A →ₗ[k] M)
  (t : E →ₗ[k] M →ₗ[k] k)
  (ha : LinearMap.range a = ker α) (hm : LinearMap.range m = ker δ)
  (first : ∀ z x, r z = α x → ∀ y, t z (u y) = p x (a y))
  (second : ∀ x y, t (δ x) y = s x (m y))

include ci cq qi ex onto hp hs iso dim adj ha hm first second in
theorem injective : Injective t := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have h : r z = 0 := by
    obtain ⟨x,hx⟩ := onto (r z)
    rw [← hx]
    apply (maximal p hp (ker α) iso dim x).mpr
    rw [← ha]
    rintro _ ⟨y,rfl⟩
    rw [← first z _ hx.symm,hz,zero_apply]
  obtain ⟨d,rfl⟩ := (ex z).mp h
  obtain ⟨x,rfl⟩ := onto d
  obtain ⟨v,hv,hi⟩ := reduced α i q p s hp hs iso dim adj x (by
    intro y hy
    obtain ⟨w,hw,e⟩ := projected α δ i q j r ci cq qi ex onto y hy
    obtain ⟨b,rfl⟩ := (show w ∈ LinearMap.range m by rw [hm]; exact hw)
    rw [← e,← adj,← second,← ci,hz,zero_apply])
  rw [ci,← hi,← ci,hv,map_zero]

end ECPoints.Global.Chase
#print axioms ECPoints.Global.Chase.injective
#print axioms ECPoints.Global.Chase.image
