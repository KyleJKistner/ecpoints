import Selmer.ExcisionTraceProcyclic
import Selmer.ContinuousFibreDiagram

/-!
# Local hypotheses at omitted primes

Density of the powers and Hausdorff separation give commutativity. For
the infinitesimal twist, invertibility of Frobenius minus one is inherited
from the original coefficient module by solving twice, in order.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ExcisionTrace
open Filter Boundary Bar ContinuousFibre

namespace Procyclic
variable {D : Type*} [Group D] {O : D → Filter D} (P : Procyclic O)

include P in
theorem commutative (mul : MulCont O)
    (sep : ∀ x y, x ≠ y → ∃ U ∈ O x, ∃ V ∈ O y, Disjoint U V) (g h : D) :
    g * h = h * g := by
  by_contra e
  obtain ⟨U,hU,V,hV,disj⟩ := sep _ _ e
  obtain ⟨G,hG,H,hH,uv⟩ := mul g h _ hU
  obtain ⟨I,hI,J,hJ,vu⟩ := mul h g _ hV
  obtain ⟨m,hm⟩ := P.dense g (inter_mem hG hJ)
  obtain ⟨n,hn⟩ := P.dense h (inter_mem hH hI)
  have left := uv _ hm.1 _ hn.1
  have right := vu _ hn.2 _ hm.2
  rw [← pow_add,add_comm,pow_add] at right
  exact Set.disjoint_left.mp disj left right

end Procyclic

open Frobenius DualNumber
open scoped Selmer.Pairing

variable {R V Γ ι : Type*} [CommRing R] [StarRing R] [AddCommGroup V] [Module R V]
  [Group Γ] {f : Translation.Form R V} {c : Cochain f Γ ι}

/-- Invertibility at a silent Frobenius persists for every direction,
including directions with nonzero value on that Frobenius. -/
theorem jet_invert (d : Direction Γ R) {g : Γ} (silent : c.Silent g) :
    Function.Bijective ((Jet.L c d g - LinearMap.id) : Module.End R[ε] (Jet.V R V)) := by
  constructor
  · intro x y eq
    have h₁ := congrArg Jet.fst eq
    have h₂ := congrArg Jet.snd eq
    simp only [LinearMap.sub_apply,LinearMap.id_apply,map_sub,Jet.fst_L,Jet.snd_L] at h₁ h₂
    have hf : Jet.fst x = Jet.fst y := silent.2.1 h₁
    rw [hf,sub_right_comm,sub_right_comm (c.L g (Jet.snd y))] at h₂
    exact Jet.ext hf (silent.2.1 (sub_left_inj.mp h₂))
  · intro x
    obtain ⟨u,hu⟩ := silent.2.2 (Jet.fst x)
    obtain ⟨v,hv⟩ := silent.2.2 (Jet.snd x + d.ψ g • c.L g u)
    refine ⟨Jet.mk R u v,Jet.ext ?_ ?_⟩
    · exact hu
    · change c.L g v - d.ψ g • c.L g u - v = Jet.snd x
      rw [sub_right_comm,show c.L g v - v = _ from hv,add_sub_cancel_right]

end Selmer.ExcisionTrace

#print axioms Selmer.ExcisionTrace.Procyclic.commutative
#print axioms Selmer.ExcisionTrace.jet_invert
