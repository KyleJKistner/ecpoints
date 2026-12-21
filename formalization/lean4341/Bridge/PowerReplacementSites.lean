import Bridge.PowerReplacementBundle

/-!
# Coordinates at actual places

For each core row, the selected primes are distinct and outside the
base retained set. Thus all labels on the selected primes together
with any subset of the kept base sites give exactly one packet.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions Selmer.Support

namespace ArrayData
variable (A : ArrayData E p d m) (D : Orientation)
variable (I : Finset Nat.Primes)
open Assignment (Inputs)

def skeleton (c : A.Core) := A.fullBatch D (A.separate.symm (c,1))

def place (c : A.Core) (i : Fin m) := (c.1 i).val

theorem separate_places (c : A.Core) : Function.Injective (A.place c) :=
  (A.skeleton Orientation.north c).separate

theorem outside_base (c : A.Core) (i : Fin m) : A.place c i ∉ A.base.kept :=
  (A.skeleton Orientation.north c).fresh i

def sites (c : A.Core) := I ∪ Finset.univ.image (A.place c)

theorem selected_mem (c : A.Core) (i : Fin m) : A.place c i ∈ A.sites I c :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem includes (c : A.Core) {v : Nat.Primes} (h : v ∈ I) : v ∈ A.sites I c :=
  Finset.mem_union_left _ h

theorem mem_sites (c : A.Core) (v : Nat.Primes) :
    v ∈ A.sites I c ↔ v ∈ I ∨ v ∈ Set.range (A.place c) := by
  simp only [sites,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range]

def index (c : A.Core) : Fin m ⊕ ↥I → ↥(A.sites I c)
  | .inl i => ⟨A.place c i,A.selected_mem I c i⟩
  | .inr v => ⟨v.val,A.includes I c v.property⟩

variable (hI : I ⊆ A.base.kept)
include hI in
theorem index_bijective (c : A.Core) : Function.Bijective (A.index I c) := by
  constructor
  · intro u v e
    have hv := congrArg Subtype.val e
    match u,v with
    | .inl i,.inl j => exact congrArg Sum.inl (A.separate_places c hv)
    | .inr a,.inr b => exact congrArg Sum.inr (Subtype.ext hv)
    | .inl i,.inr v =>
      have eq : A.place c i = v.val := hv
      exact (A.outside_base c i (eq.symm ▸ hI v.property)).elim
    | .inr v,.inl i =>
      have eq : v.val = A.place c i := hv
      exact (A.outside_base c i (eq ▸ hI v.property)).elim
  · intro v
    rcases (A.mem_sites I c v.val).mp v.property with hv|⟨i,hi⟩
    · exact ⟨.inr ⟨_,hv⟩,Subtype.ext rfl⟩
    · exact ⟨.inl i,Subtype.ext hi⟩

def indexing (hI : I ⊆ A.base.kept) (c : A.Core) : (Fin m ⊕ ↥I) ≃ ↥(A.sites I c) :=
  Equiv.ofBijective _ (A.index_bijective I hI c)

def packetAt (hI : I ⊆ A.base.kept) (c : A.Core) :
    Inputs p d (A.sites I c) ≃ Packet p d m I :=
  (Equiv.arrowCongr (A.indexing I hI c).symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem packet_selected (c : A.Core) (z : Inputs p d (A.sites I c)) (i : Fin m) :
    (A.packetAt I hI c z).1 i = z ⟨A.place c i,A.selected_mem I c i⟩ := rfl

theorem packet_base (c : A.Core) (z : Inputs p d (A.sites I c)) (v : ↥I) :
    (A.packetAt I hI c z).2 v = z ⟨v.val,A.includes I c v.property⟩ := rfl

end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.index_bijective
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.packetAt
