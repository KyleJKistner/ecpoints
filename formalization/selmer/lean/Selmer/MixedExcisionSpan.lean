import Selmer.MixedStep
import Selmer.SpanEndpoint

/-!
# Excision into a realization with an independent integral trace

The scalar normalization of the large endpoint is compared just on local
residual two-cocycles. The prescribed small columns are compared to the
ordinary global basis after inflation. No map between contractions enters
either comparison.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.MixedModel.Data
open ContinuousFibre Primitive ResidualRows Boundary Bar Subcomplex
  ResidualSplitting Reduction ScalarRealization ScalarRealization.Compact
  ExcisionTrace Matrix Comparison

variable {E k V W Γ S ι : Type*} [CommRing E] [StarRing E] [Finite E]
  [Field k] [StarRing k] [AddCommGroup V] [Module E V] [AddCommGroup W] [Module k W]
  [Group Γ] {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {L : Γ →* Module.End E V} {L₀ : Γ →* Module.End k W}
  {F : Diagram A L N O} {G : Diagram A L₀ N O}
  {f : Translation.Form E V} {f₀ : Translation.Form k W}
  {χ : Γ →* E} {χ₀ : Γ →* k} {p : V →+ W}

section Trace
variable {red : Chart.Transition p f χ f₀ χ₀ L L₀}
  {charts : Chart.Family p (RingHom.ker red.ρ) f χ f₀ χ₀ F G}
  (D : MixedModel.Data red charts) [Fintype S] (v : ScalarRealization.Data A χ₀ N O)

/-- The integral trace has the prescribed reduction on local scalar cycles. -/
def Normalized : Prop :=
  ∀ w : ∀ a, ScalarRealization.cycles (χ₀.comp (A.loc a)) (O a),
    reducedTrace A red.surj D.tr (0,fun a => (w a).val) =
    v.base (0,fun a => (w a).val)

theorem normalized_left [Algebra k E] [FiniteDimensional k E]
    (split : ∀ a, red.ρ (algebraMap k E a) = a)
    (van : Vanishing χ₀ N) (norm : D.Normalized v)
    (x : F.X) (y : F.Y)
    (hx : F.differential₁ x ∈ RingHom.ker red.ρ • (⊤ : Submodule E F.Y))
    (hy : charts.tail.g y = 0) :
    Ideal.Quotient.mk (RingHom.ker red.ρ) (D.cups.P y x) =
      Ideal.Quotient.mk (RingHom.ker red.ρ)
        (v.trace E (RawFibre.left A f L y.val x.val)) := by
  let aug : E →ₐ[k] k := { red.ρ with commutes' := split }
  have read (z : A.Top E) : red.ρ (v.trace E z) = v.base (top A red.ρ z) :=
    v.read E aug.toLinearMap z
  rw [Ideal.Quotient.eq,RingHom.mem_ker,map_sub,sub_eq_zero,D.reduce_left,read,
    left_map A red.act red.pair]
  obtain ⟨w,hw⟩ := Compact.reduce van F.loc (D.closed_left x y hx hy)
  have a := zero_on_B D.kill₀ hw
  have b := zero_on_B v.base_descends hw
  rw [map_sub,sub_eq_zero] at a b
  exact a.trans ((norm w).trans b.symm)

end Trace

variable {Λ T U : Type*} [Group Λ] [Fintype T] [Fintype S]
  [Algebra k E] [FiniteDimensional k E] [Fintype ι] [DecidableEq ι]
  {B : Sites Λ U} {e : Retain U T} {r : Arrow B A}
  {N' : Λ → Filter Λ} {O' : ∀ v, B.D v → Filter (B.D v)}
  {L' : Λ →* Module.End E V} {ξ : Λ →* k}
  {H : Diagram B L' N' O'} {K : Diagram (e.old B) L' N' (e.filters B O')}
  {red : Chart.Transition p f χ f₀ (ξ.comp r.φ) L L₀}
  {charts : Chart.Family p (RingHom.ker red.ρ) f χ f₀ (ξ.comp r.φ) F G}
  {D : MixedModel.Data red charts}
  {b : Basis ι k (GlobalSelmer G)} {M M' : Matrix ι ι E}
  (J : e.Added H K) (P : r.Fits H F)
  (u : ScalarRealization.Data (e.old B) ξ N' (e.filters B O'))
  (v : ScalarRealization.Data A (ξ.comp r.φ) N O)
  (sim : ∀ g a b, f.pair (L' g a) (L' g b) = twist E ξ g * f.pair a b)
  (good : ∀ a, (K.pos a).Good f ((twist E ξ).comp ((e.old B).loc a)))
  (van : Vanishing ξ N') (van' : Vanishing (ξ.comp r.φ) N)
  (agree : (e.drop B).EqualSum (O := O') (χ := ξ) r u v)
  (split : ∀ a, red.ρ (algebraMap k E a) = a)
  (norm : D.Normalized v)

variable {R : Type*} [AddCommGroup R] [Module E R]
  {C : ℕ → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module E (C i)]
  {g : K.Y →ₗ[E] C 0} {d : ∀ i, C i →ₗ[E] C (i+1)} {j : R →ₗ[E] C 0}
  {Q : Tail.Model K.differential₀ K.differential₁ g d j (action M)}
  {h : (ι → E) →ₗ[E] K.X} {t : E} {χ' : Λ →* E}
  {tr : (e.old B).Top E →ₗ[E] E}
  (src : Admissible (e.old B) L' K.X K.Y K.B f χ' N' (e.filters B O'))
  (kill : Descends (e.old B) χ' tr N' (e.filters B O'))
  (sim' : ∀ g x y, f.pair (L' g x) (L' g y) = χ' g * f.pair x y)
  (trace : ∀ z, tr z = u.trace E z)
  (criterion : ∀ y, g y = 0 ↔ upper (e.old B) L' y.val = 0)
  (half : t + t = 1)
  (reps : ∀ i, ∃ z : selmerCycles G, z.val = p ∘ ((h (Pi.single i 1)).val.1 ∘ r.φ) ∧
    classOfGlobal G z = b i)

include J P sim good van van' agree split norm trace criterion half reps in
set_option maxHeartbeats 1800000 in
/-- The endpoint matrices are joined by the omission section followed by
inflation. Only the smaller presentation and the global basis on the
enlarged support enter the alignment argument. -/
theorem Realizes.joined_added (dst : D.Realizes b M')
    (model : Presentation.IsPresentation (RingHom.ker red.ρ) t h
      (src.evaluated kill sim' K.stable).cups Q) :
    Transfer.Joined (RingHom.ker red.ρ) M M' := by
  letI := RingHom.ker_isMaximal_of_surjective red.ρ red.surj
  have ht : t = D.half := by
    calc
      t = t * (D.half + D.half) := by rw [D.half_spec,mul_one]
      _ = (t+t) * D.half := by rw [mul_add,add_mul]
      _ = D.half := by rw [half,one_mul]
  rw [ht] at model
  obtain ⟨_,T',model',rep⟩ := dst
  have dst' : Presentation.IsPresentation.{_,_,_,_,_,_,_,0,0} (RingHom.ker red.ρ)
      D.half T'.low.i₁ D.cups T' :=
    { model' with lifts := fun a => by rw [sub_self]; exact Submodule.zero_mem _ }
  let W := J.silent.span
  have align := Transfer.align_models F G D.nil.choose_spec (fun a => (charts a).terms)
    D.ker red.act (fun a => (charts a).low) red.onto (fun a => (charts a).compare)
    model dst' (W.forward P) (W.second P) (W.middle P) (by
      intro i
      obtain ⟨z,hz,ez⟩ := reps i
      obtain ⟨z',hz',ez'⟩ := rep i
      obtain ⟨w,hw⟩ := (global_exact G (z-z')).mp (by rw [map_sub,ez,ez',sub_self])
      rw [Submodule.coe_sub,hz,hz'] at hw
      exact ⟨w,hw⟩)
  have closed := W.closed P criterion charts.tail.criterion
  have old := src.inputs kill sim' (stable := K.stable) criterion
  let large := F.admissible f χ (fun a => (charts a).good)
  have new := large.inputs D.kill D.sim (stable := F.stable) charts.tail.criterion
  refine Transfer.of_presentations model dst' (W.forward P) (W.second P) align
    D.fix_quot (W.middle P) closed ?_ ?_ ?_ ?_
  · exact fun _ _ hx hy => BarSymmetry.residual_skew old D.fix_quot hx hy
  · exact fun _ _ hx hy => BarSymmetry.residual_skew new D.fix_quot hx hy
  · exact BarSymmetry.boundary (C := charts.tail.C) new
      (large.bottomInputs D.kill D.sim (low := F.low))
  · intro x y hx hy
    have hx' : F.differential₁ (W.forward P x) ∈ RingHom.ker red.ρ • (⊤ : Submodule E F.Y) := by
      rw [W.middle]
      exact map_filtration _ hx
    refine (D.normalized_left v split van' norm _ _ hx' (closed y hy)).trans ?_
    change _ = Ideal.Quotient.mk (RingHom.ker red.ρ)
      (tr (RawFibre.left (e.old B) f L' y.val x.val))
    rw [trace]
    exact W.isometry P sim (J.silent.good f _ good J.zero) van u v agree
      (fun a ha => RingHom.mem_ker.mpr ((D.fix a).trans ha)) x y hx ((criterion y).mp hy)

end Selmer.MixedModel.Data

#print axioms Selmer.MixedModel.Data.normalized_left
#print axioms Selmer.MixedModel.Data.Realizes.joined_added
