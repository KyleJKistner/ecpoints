import MRField.Release.ScoutLatGraph

/-!
# Extend a parameter-compatible homomorphism one element at a time

A subgroup in the product is the graph of a partial homomorphism
if it has no nonzero vertical element. The cyclic extension is again
such a graph because the class of the new first coordinate has order p.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 5500
namespace MRScout.Lattice.Graph
open MRField MRScout.Tower Function
open scoped Classical
variable {M N Z W : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup W]
  {D : AddMonoid.End M} {E : AddMonoid.End N} {F : AddMonoid.End W} {l t c r : ℕ}
variable {p a : ℕ}
variable {H I : AddSubgroup (M × N)}

structure Good (D : AddMonoid.End M) (E : AddMonoid.End N) (H : AddSubgroup (M × N)) : Prop where
  stable (z : M × N) : z ∈ H → pair D E z ∈ H
  unique (y : N) : (0,y) ∈ H → y = 0

theorem Good.agree (h : Good D E H) {x : M} {y z : N} (hy : (x,y) ∈ H) (hz : (x,z) ∈ H) :
    y = z := sub_eq_zero.mp (h.unique _ (by
      have e := H.sub_mem hy hz
      change (x-x,y-z) ∈ H at e
      rwa [sub_self] at e))

def domain (H : AddSubgroup (M × N)) := H.map (AddMonoidHom.fst M N)

theorem mem {x : M} : x ∈ domain H ↔ ∃ y, (x,y) ∈ H := by
  constructor
  · rintro ⟨⟨x',y⟩,h,h'⟩
    change x' = x at h'
    exact ⟨y,h' ▸ h⟩
  · rintro ⟨y,h⟩
    exact ⟨(x,y),h,rfl⟩

theorem maximal (h : Good D E H) : ∃ S, H ≤ S ∧ Maximal (Good D E) S := by
  apply zorn_le_nonempty₀ {S | Good D E S} _ H h
  intro c hc chain a₀ ha
  have iffS := fun {z : M × N} =>
    AddSubgroup.mem_sSup_of_directedOn (show c.Nonempty from ⟨a₀,ha⟩) chain.directedOn (x := z)
  refine ⟨sSup c,?_,fun _ hv => le_sSup hv⟩
  change Good D E (sSup c)
  constructor
  · intro z hz
    obtain ⟨S,hs,hm⟩ := iffS.mp hz
    exact le_sSup hs ((show Good D E S from hc hs).stable z hm)
  · intro y hy
    obtain ⟨S,hs,hm⟩ := iffS.mp hy
    exact (show Good D E S from hc hs).unique y hm

variable [Fact p.Prime]

theorem extend (h : Good D E H) (hd : poly p a D = 0) (he : poly p a E = 0)
    {x : M} {y : N} (outside : x ∉ domain H) (ready : (D x,E y) ∈ H) :
    Good D E (H ⊔ AddSubgroup.zmultiples (x,y)) := by
  have pz := step h.stable (relation hd he) (x := (x,y)) ready
  have px : p • x ∈ domain H := mem.mpr ⟨p • y,pz⟩
  constructor
  · intro z hz
    obtain ⟨v,hv,w,hw,rfl⟩ := AddSubgroup.mem_sup.mp hz
    obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
    rw [map_add,map_zsmul]
    exact AddSubgroup.mem_sup_left (H.add_mem (h.stable v hv) (H.zsmul_mem ready n))
  · intro b hb
    obtain ⟨⟨u,v⟩,hv,w,hw,e⟩ := AddSubgroup.mem_sup.mp hb
    obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
    have hu : n • x = -u := eq_neg_of_add_eq_zero_left (show n • x + u = 0 by
      rw [add_comm];exact congrArg Prod.fst e)
    have hn : n • x ∈ domain H := by rw [hu]; exact (domain H).neg_mem (mem.mpr ⟨v,hv⟩)
    have hy : n • (x,y) ∈ H := by
      obtain ⟨m,hm⟩ := multiple outside px n hn
      rw [hm,mul_comm,mul_smul,natCast_zsmul]
      exact H.zsmul_mem pz m
    exact h.unique b (e ▸ H.add_mem hv hy)

theorem previous (maxH : Maximal (Good D E) H) (hd : poly p a D = 0)
    (he : poly p a E = 0) (onto : Surjective E) (x : M) (hx : D x ∈ domain H) :
    x ∈ domain H := by
  by_contra h
  obtain ⟨y,hy⟩ := mem.mp hx
  obtain ⟨t,ht⟩ := onto y
  have e := extend maxH.1 hd he h (y := t) (by rw [ht];exact hy)
  have inc := maxH.2 e le_sup_left
  exact h (mem.mpr ⟨t,inc (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _))⟩)

end MRScout.Lattice.Graph
#print axioms MRScout.Lattice.Graph.maximal
#print axioms MRScout.Lattice.Graph.extend
#print axioms MRScout.Lattice.Graph.previous
