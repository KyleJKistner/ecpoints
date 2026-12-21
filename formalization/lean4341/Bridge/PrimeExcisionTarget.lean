import Bridge.PrimeExcisionModel

/-!
# Constructing the target model from the source arithmetic

The two models use one residue diagram. In degree three the continuous
positive terms recover the extension uniquely by evaluating constant
cochains. The residual trace depends only on the map from the prime ring.
Consequently all residual cohomology tests pass from source to target.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical


open Selmer.ContinuousFibre Selmer.ResidualRows
open Selmer.ContinuousTail Selmer.ProjectiveTables ScalarRealization.Compact

section Auxiliary

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {p : Nat.Primes}

theorem unique_residue (ρ : R →+* ZMod p)
    {n : ℕ} (nil : RingHom.ker ρ ^ n = ⊥) (ψ : R →+* ZMod p) (a : R) : ψ a = ρ a := by
  let z := (ρ a).val
  have hz : (z : ZMod p) = ρ a := ZMod.natCast_zmod_val _
  have ha : a - z ∈ RingHom.ker ρ := by
    rw [RingHom.mem_ker,map_sub,map_natCast,hz,sub_self]
  have h := Ideal.pow_mem_pow ha n
  rw [nil,Ideal.mem_bot] at h
  rw [← hz,← map_natCast ψ,← sub_eq_zero,← map_sub]
  by_contra hne
  exact pow_ne_zero n hne (by rw [← map_pow,h,map_zero])

theorem split_residue [Algebra (ZMod p) R] (ρ : R →+* ZMod p) (z : ZMod p) :
    ρ (algebraMap (ZMod p) R z) = z :=
  DFunLike.congr_fun (show ρ.comp (algebraMap (ZMod p) R) = RingHom.id (ZMod p) from
    Subsingleton.elim _ _) z

theorem fix_residue [StarRing R] (ρ : R →+* ZMod p)
    {n : ℕ} (nil : RingHom.ker ρ ^ n = ⊥) (a : R) : ρ (star a) = ρ a :=
  unique_residue ρ nil (ρ.comp (starRingEnd R)) a

private theorem incl_values {G : Type*} [Group G] {N : G → Filter G}
    {U W : Submodule R V} (h : values3 U N ≤ values3 W N) : U ≤ W := by
  intro x hx
  have c : (fun _ _ _ : G => x) ∈ values3 U N :=
    ⟨fun _ _ _ => ⟨Set.univ,Filter.univ_mem,Set.univ,Filter.univ_mem,
      Set.univ,Filter.univ_mem,fun _ _ _ _ _ _ => rfl⟩,fun _ _ _ => hx⟩
  exact (h c).2 1 1 1

theorem tail_unique {Γ S : Type*} [Group Γ] {A : Sites Γ S}
    {μ : Γ →* Module.End R V} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
    {F : Diagram A μ N O} (X Y : ContinuousTail.Extension F) : X = Y := by
  have eq : X.U = Y.U := by
    funext v
    have h := (X.degree3 v).symm.trans (Y.degree3 v)
    exact le_antisymm (incl_values h.le) (incl_values h.ge)
  cases X
  cases Y
  cases eq
  rfl

end Auxiliary

section Target
variable {p : Nat.Primes} [StarRing (ZMod p)] {B C V W X Γ S : Type*}
  [CommRing B] [StarRing B]
  [CommRing C] [StarRing C] [Algebra (ZMod p) C]
  [AddCommGroup V] [Module B V] [AddCommGroup W] [Module (ZMod p) W]
  [AddCommGroup X] [Module C X] [Group Γ] [Fintype S]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {μ : Γ →* Module.End B V} {ν : Γ →* Module.End (ZMod p) W} {κ : Γ →* Module.End C X}
  {F : Diagram A μ N O} {G : Diagram A ν N O} {H : Diagram A κ N O}
  {f : Translation.Form B V} {f₀ : Translation.Form (ZMod p) W} {f' : Translation.Form C X}
  {χ : Γ →* B} {ξ : Γ →* ZMod p} {χ' : Γ →* C} {pr : V →+ W} {q : X →+ W}
  {n : ℕ} {ω : Γ →* ZMod n} {T : MixedTrace.Data A ω N O}
  {hn : 0 < n} {φ : ZMod n →+* B}
  {red : Chart.Transition pr f χ f₀ ξ μ ν}
  {charts : Chart.Family pr (RingHom.ker red.ρ) f χ f₀ ξ F G}
  (D : T.Input hn φ red charts)
  (red' : Chart.Transition q f' χ' f₀ ξ κ ν)
  (charts' : Chart.Family q (RingHom.ker red'.ρ) f' χ' f₀ ξ H G)

include D in
theorem target (eq : χ' = twist C ξ) {d : ℕ} (nil : RingHom.ker red'.ρ ^ d = ⊥)
    (ker : ∀ x, q x = 0 → x ∈ RingHom.ker red'.ρ • (⊤ : Submodule C X))
    (sim : ∀ g x y, f'.pair (κ g x) (κ g y) = χ' g * f'.pair x y) :
    T.Input hn ((algebraMap (ZMod p) C).comp (red.ρ.comp φ)) red' charts' := by
  have e : red'.ρ.comp ((algebraMap (ZMod p) C).comp (red.ρ.comp φ)) = red.ρ.comp φ :=
    Subsingleton.elim _ _
  exact {
    character := fun g => by
      rw [eq,RingHom.comp_apply,D.residue_character]
      rfl
    nil := ⟨_,nil⟩
    odd := D.odd
    kernel := ker
    fix := fix_residue _ nil
    sim := sim
    fixed := D.fixed
    finite := D.finite
    dims := D.dims
    tateDual := by rw [e]; exact D.tateDual
    compact := by rw [e]; exact D.compact
    globalDual := by rw [e]; exact D.globalDual
    topDual := D.topDual
    cd := by rw [tail_unique charts'.residualTail charts.residualTail]; exact D.cd }

end Target
end ECPoints.Global.Prime.Excision

#print axioms ECPoints.Global.Prime.Excision.target
#print axioms ECPoints.Global.Prime.Excision.unique_residue
