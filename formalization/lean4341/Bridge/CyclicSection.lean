import Bridge.CyclicVanishing

/-!
# Extending a partial primitive across open cosets

We choose representatives constant on right cosets with representative
one for the subgroup. A corrected primitive on the open subgroup then
extends continuously with the same differential on the left.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200
namespace ECPoints.Global.Cyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Procyclic Selmer Selmer.Bar Selmer.Primitive Selmer.ScalarRealization
open Function Filter Topology

variable {G H k : Type} [Group G] [Group H] [Field k]
  (r : H →* G)

structure Section where
  tail : G → G
  part : G → H
  split : ∀ g, r (part g) * tail g = g
  one : tail 1 = 1
  stable : ∀ i g, tail (r i * g) = tail g

private def pick (U : Set G) : G := by
  classical
  exact if 1 ∈ U then 1 else if h : U.Nonempty then h.choose else 1

theorem hasSection : Nonempty (Section r) := by
  let U (g : G) : Set G := {x | g*x⁻¹ ∈ r.range}
  have m (g : G) : pick (U g) ∈ U g := by
    have hn : (U g).Nonempty := ⟨g,by show g*g⁻¹ ∈ r.range; rw [mul_inv_cancel]; exact one_mem _⟩
    unfold pick
    split
    · assumption
    · exact Exists.choose_spec hn
  have h (g : G) : ∃ a : H, r a * pick (U g) = g := by
    obtain ⟨a,ha⟩ := m g
    exact ⟨a,by rw [ha,inv_mul_cancel_right]⟩
  choose part hp using h
  refine ⟨⟨fun g => pick (U g),part,hp,?_,fun i g => ?_⟩⟩
  · have h1 : (1 : G) ∈ U 1 := by
      show 1*(1:G)⁻¹ ∈ r.range
      simp
    exact ite_eq_left h1
  congr 1
  ext x
  change (r i * g)*x⁻¹ ∈ r.range ↔ g*x⁻¹ ∈ r.range
  rw [mul_assoc,Subgroup.mul_mem_cancel_left _ (show r i ∈ r.range from ⟨i,rfl⟩)]

namespace Section
variable {r} (R : Section r)

theorem part_mul (inj : Injective r) (i : H) (g : G) :
    R.part (r i * g) = i * R.part g := by
  apply inj
  apply mul_right_cancel (b := R.tail g)
  rw [map_mul,mul_assoc,R.split]
  exact (by simpa only [R.stable] using R.split (r i * g))

theorem tail_image (i : H) : R.tail (r i) = 1 := by
  simpa only [mul_one,R.one] using R.stable i 1

theorem part_image (inj : Injective r) (i : H) : R.part (r i) = i := by
  apply inj
  simpa only [R.tail_image,mul_one] using R.split (r i)

variable [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G]

theorem tail_lc (op : IsOpenMap r) : IsLocallyConstant R.tail := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have h : ∀ᶠ x in 𝓝 g, x*g⁻¹ ∈ r.range := by
    have o : IsOpen (r.range : Set G) := op.isOpen_range
    exact (continuousAt_id.mul continuousAt_const).eventually
      (o.mem_nhds (by show g*g⁻¹ ∈ r.range; rw [mul_inv_cancel]; exact one_mem _))
  filter_upwards [h] with x hx
  obtain ⟨i,hi⟩ := hx
  have e := R.stable i g
  rw [hi,inv_mul_cancel_right] at e
  exact e

theorem part_continuous (inj : Injective r) (op : IsOpenMap r) : Continuous R.part := by
  have h : Continuous (r ∘ R.part) := by
    have he : r ∘ R.part = fun g => g * (R.tail g)⁻¹ := by
      funext g
      exact eq_mul_inv_of_mul_eq (R.split g)
    rw [he]
    exact continuous_id.mul (R.tail_lc op).continuous.inv
  rw [continuous_def]
  intro U hU
  simpa only [Set.preimage_comp,Set.preimage_image_eq _ inj] using (op U hU).preimage h

def extend (χ : G →* k) (z : G → G → k) (b : H → k) (g : G) : k :=
  b (R.part g) - z (r (R.part g)) (R.tail g) + χ (r (R.part g)) * z 1 1

variable {χ : G →* k} {z : G → G → k} {b : H → k}

theorem extend_lc (inj : Injective r) (op : IsOpenMap r) (cr : Continuous r)
    (hc : LC₁ (𝓝) χ) (hz : LC₂ (𝓝) z) (hb : LC₁ (𝓝) b) :
    LC₁ (𝓝) (R.extend χ z b) := by
  have cp := R.part_continuous inj op
  have ce := cr.comp cp
  intro g
  obtain ⟨U,hU,V,hV,e⟩ := hz (r (R.part g)) (R.tail g)
  filter_upwards [cp.continuousAt (hb _),ce.continuousAt (hc _),
    ce.continuousAt hU,(R.tail_lc op).continuous.continuousAt hV] with x hx he hu hv
  change b (R.part x) = b (R.part g) at hx
  change χ (r (R.part x)) = χ (r (R.part g)) at he
  rw [extend,extend,hx,he,e (r (R.part x)) hu _ hv]

end Section

namespace Section
variable {r} (R : Section r) {χ : G →* k} {z : G → G → k} {b : H → k}

theorem extend_image (inj : Injective r) (hd : s2 χ z = 0) (i : H) :
    R.extend χ z b (r i) = b i := by
  have e : χ (r i) * z 1 1 - z (r i*1) 1 + z (r i) (1*1) - z (r i) 1 = 0 :=
    congrFun (congrFun (congrFun hd (r i)) 1) 1
  rw [mul_one,mul_one] at e
  rw [extend,R.part_image inj,R.tail_image]
  linear_combination e

theorem extend_left (inj : Injective r) (hd : s2 χ z = 0) (i : H)
    (hi : ∀ j, s1 (χ.comp r) b i j = z (r i) (r j)) (g : G) :
    s1 χ (R.extend χ z b) (r i) g = z (r i) g := by
  have e := congrFun (congrFun (congrFun hd (r i)) (r (R.part g))) (R.tail g)
  rw [s2,Boundary.d₂,R.split,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply] at e
  have h := hi (R.part g)
  rw [s1,MonoidHom.comp_apply] at h
  rw [s1,R.extend_image inj hd,extend,extend,R.part_mul inj,R.stable,map_mul,map_mul]
  linear_combination h - e

end Section

end ECPoints.Global.Cyclic

#print axioms ECPoints.Global.Cyclic.Section.extend_left
