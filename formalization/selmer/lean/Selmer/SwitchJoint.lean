import Selmer.SwitchIntegral
import Selmer.SwitchSlope
import Selmer.MixedExcisionTarget

/-!
# One matrix for binary characters and the marked derivative

Fix the support, coefficient systems and marked switch data. The same
matrix computes every binary specialization and has the prescribed
first derivative after the old coordinates have been substituted.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing
open ContinuousFibre ResidualRows Boundary Subcomplex ScalarRealization
  ScalarRealization.Compact ExcisionTrace Matrix DualNumber TrivSqZeroExt
  ProjectiveTables Normalize Duality Frobenius
open scoped Selmer.Pairing
attribute [local instance] JetRing.finite TraceExtension.dual_finite

variable {R k Γ S W I ι d J Y Λ Z : Type*}
  [CommRing R] [StarRing R] [Finite R] [Field k] [StarRing k] [TrivialStar k] [Finite k]
  [Group Γ] [Fintype S] [AddCommGroup W] [Module k W]
  [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
  [CommRing J] [StarRing J] [AddCommGroup Y] [Module J Y] [Group Λ]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {p : ℕ} [NeZero p] {a : Γ →* Matrix I I R} {ν : Γ →* Switches ι p}
  {F : Diagram A (universal a ν) N O} {L₀ : Γ →* Module.End k W}
  {G : Diagram A L₀ N O}
  {f : Translation.Form (GroupRing R (Switches ι p)) (I → GroupRing R (Switches ι p))}
  {f₀ : Translation.Form k W} {χ : Γ →* GroupRing R (Switches ι p)}
  {redV : (I → GroupRing R (Switches ι p)) →+ W}
  {n : ℕ} {ω : Γ →* ZMod n} {hn : 0 < n}
  {T : MixedTrace.Data A ω N O} {φ : ZMod n →+* GroupRing R (Switches ι p)}
  {Λ₂ U T₀ : Type*} [Group Λ₂] [Fintype T₀]
  {B : Sites Λ₂ U} {e : Retain U T₀} {r : Arrow B A} {ξ : Λ₂ →* k}
  {red : Chart.Transition redV f χ f₀ (ξ.comp r.φ) (universal a ν) L₀}
  {charts : Chart.Family redV (RingHom.ker red.ρ) f χ f₀ (ξ.comp r.φ) F G}
  {π : J} {fJ : J →+* R}
  {q : Λ →* Γ} {M : Λ → Filter Λ} {inertia : Z → Subgroup Λ} {ζ : R}

variable {C Γ₀ : Type*} [CommRing C] [StarRing C] [Algebra k C] [Finite C]
  [FiniteDimensional k C] [Group Γ₀]
  {fC : Translation.Form C (I → C)} {c : Cochain fC Γ₀ d} {dir : Direction Γ₀ C}
  {l : Λ₂ →* Γ₀} {N' : Λ₂ → Filter Λ₂} {O' : ∀ v, B.D v → Filter (B.D v)}
  {H : Diagram B ((Jet.L c dir).comp l) N' O'}
  {K₀ : Diagram (e.old B) ((Jet.L c dir).comp l) N' (e.filters B O')}
  {F' : Diagram A ((Jet.L c dir).comp (l.comp r.φ)) N O}
  {χ' : Γ →* C[ε]} {pr : Jet.V C (I → C) →+ W}
  {red' : Chart.Transition pr (Jet.form fC) χ' f₀ (ξ.comp r.φ)
    ((Jet.L c dir).comp (l.comp r.φ)) L₀}
  {charts' : Chart.Family pr (RingHom.ker red'.ρ) (Jet.form fC) χ' f₀ (ξ.comp r.φ) F' G}
  {D' : MixedModel.Data red' charts'}
  {m₀ : Ideal C[ε]} [m₀.IsMaximal]
  {x : d → Λ₂ → Jet.V C (I → C)} {Z₀ : Matrix d d C}

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 4500 in
/-- Read the integral specializations and one marked derivative simultaneously.
The support and normalization data concern cochains and residual classes.
There is no hypothesis relating the two matrix presentations. -/
theorem binary_marked
    (D : T.Input hn φ red charts) (b : Basis d k (GlobalSelmer G))
    (cover : AllPlaces.Cover q N M inertia) (sites : AllPlaces.Retained A O q M)
    (ρ : R →+* k) (res : red.ρ = residue (Switches ι p) ρ)
    (hp : Irreducible p) (hc : (p : k) = 0)
    (chain : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (starf : ∀ t, fJ (star t) = star (fJ t)) (hπ : Associated (star π) π) (m : ℕ)
    (root : ζ ^ p = 1) (unitary : ζ * star ζ = 1)
    (split : ∀ v, PositiveQuotient.SplitTerms (F.pos v))
    (K : ∀ e : ι → Bool, Integral a ν (character root (bitVector p e)) F L₀ π m fJ Y)
    (β : R →+* C) (lift : ∀ z, red'.ρ (algebraMap C C[ε] (β z)) = ρ z)
    (t : ι → C[ε]) (sq : ∀ i, t i ^ 2 = 0) (hc' : (p : C[ε]) = 0)
    (h : ι) (eps : t h = ε) (other : ∀ i, i ≠ h → (t i).snd = 0)
    (η : Γ → Fin p) (inverse : ∀ g, (ν g).toAdd h = -η g)
    (direction : ∀ g, dir.ψ (l (r.φ g)) = ((η g).val : C))
    (base : ∀ g x, c.L (l (r.φ g)) x = («prefix» t sq hc' (ν g)).fst • ((a g).map β *ᵥ x))
    (one : ∀ v x, x ∈ (F.pos v).u1 →
      (fun g => readVector ((algebraMap C C[ε]).comp β) t sq hc' (flow C I) (x g)) ∈ (F'.pos v).u1)
    (two : ∀ v z, z ∈ (F.pos v).u2 → (fun g h =>
      readVector ((algebraMap C C[ε]).comp β) t sq hc' (flow C I) (z g h)) ∈ (F'.pos v).u2)
    (reduce : ∀ x, pr (readVector ((algebraMap C C[ε]).comp β) t sq hc' (flow C I) x) = redV x)
    (added : e.Added H K₀) (P : r.Fits H F')
    (u : ScalarRealization.Data (e.old B) ξ N' (e.filters B O'))
    (v : ScalarRealization.Data A (ξ.comp r.φ) N O)
    (cond : ∀ j, Conditions (ξ.comp (B.loc j)) (O' j)) (i : T₀ ↪ S)
    (extra : ∀ w ∉ Set.range i, r.j w ∉ Set.range e.i)
    (matchOld : ∀ z (b : ∀ j, (cond j).H2),
      (e.drop B).contribution (e.continuous B N' O') u z (cond (e.i z)) (b (e.i z)) =
        r.contribution P.continuous v (i z) (cond (r.j (i z))) (b (r.j (i z))))
    (van : Vanishing ξ N') (van' : Vanishing (ξ.comp r.φ) N)
    (scalars : ∀ a, red'.ρ (algebraMap k C[ε] a) = a)
    (norm : D'.Normalized v) (normSrc : D.model.Normalized v)
    (marked : ActionSwitch.Endpoint K₀ (Jet.form fC) u m₀ x Z₀)
    (reps : ∀ j, ∃ z : selmerCycles G, z.val = pr ∘ (x j ∘ r.φ) ∧ classOfGlobal G z = b j)
    (ann : ∀ a ∈ m₀, ∀ i j, a.fst * Z₀ i j = 0) :
    ∃ Δ : Matrix d d (GroupRing R (Switches ι p)),
      D.model.Realizes b Δ ∧ Δᴴ = -Δ ∧ Δ.map red.ρ = 0 ∧
      (∀ i, readAt ((algebraMap C C[ε]).comp β) t sq hc' (generator R p i) = 1 + t i) ∧
      Δ.map (readAt ((algebraMap C C[ε]).comp β) t sq hc') = Pairing.deform 0 Z₀ ∧
      ∀ e : ι → Bool,
        (∀ i : ι, specialize root (bitVector p e) (generator R p i) = ζ ^ (bitVector p e i).val) ∧
        ρ.comp (specialize root (bitVector p e)) = red.ρ ∧
        Nonempty (Kernel (Δ.map (specialize root (bitVector p e))) ≃ₗ[R] FibreSubgroup.Sel (K e).fibre) ∧
        (letI : Module J (Coker (Δ.map (specialize root (bitVector p e)))) :=
            Module.compHom (Coker (Δ.map (specialize root (bitVector p e)))) fJ
         Nonempty (Coker (Δ.map (specialize root (bitVector p e))) ≃ₗ[J] ModScalar
           (StarDual (sites.subgroup (K e).action inertia (K e).places) (Pruefer p)) (π ^ m))) := by

  obtain ⟨Δ,src,sk,zero,all⟩ :=
    binary_family D b cover sites ρ res hp hc chain starf hπ m root unitary split K
  let θ := (algebraMap C C[ε]).comp β
  have same := (readAt_residue θ t sq hc' red'.ρ ρ lift).trans res.symm
  have equiv := signed_action a ν β t sq hc' c dir (l.comp r.φ) h eps other η inverse direction base
  have change := readAt_change (F := F) (H := F') θ t sq hc' (flow C I) equiv one two
  letI := Module.Free.of_equiv (flow C I)
  letI := Module.Finite.equiv (flow C I)
  refine ⟨Δ,src,sk,zero,readAt_gen θ t sq hc',?_,all⟩
  exact src.switch_endpoint change (fun z => DFunLike.congr_fun same z) reduce
    added P u v cond i extra matchOld van van' scalars norm normSrc marked reps ann

end Selmer.SwitchRing

#print axioms Selmer.SwitchRing.binary_marked
