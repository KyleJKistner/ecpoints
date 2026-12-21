import Bridge.HaarFiniteBoxProfile
import Bridge.PowerCanonical
import Bridge.NorthQuiet

/-!
# Simultaneous presentations on the actual finite ramification support

Vanishing of every variation on all non-quiet local groups in the world
is too strong for the sampled characters. Factor through the bad primes
and the ramification of the baseline and variations. Enlarge this set by
two quiet primes for the duality argument. The remaining non-quiet sites
are precisely among the retained places of the baseline.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 8900

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Curve
open ECPoints.Global ECPoints.Global.RelativeVariety Residues ECPoints.Global.NorthBridge
open Selmer Selmer.Primitive Selmer.KummerPreimage Selmer.Normalize
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic Matrix
open Filter Function Topology ECPoints.PrimePowerSwitch
open scoped Classical Fin.CommRing ECPoints.Tate

variable {p : Nat.Primes} {k : ℕ} {I : Type} {s : Set Nat.Primes}

theorem decode_zero_of_one (χ : ProfileChar p k) (g : GQ) (h : χ g = 1) :
    decode p k χ (.ofMul g) = 0 := by
  change (coord p k).symm (χ g).toAdd = 0
  rw [h]
  exact map_zero _

/-- Factor through exactly the indicated support, without enlarging it. -/
theorem factors_on (χ : ProfileChar p k) (hc : IsLocallyConstant χ)
    (hu : ∀ q ∉ s, ¬IsRamifiedAt q χ) : Higher.Factors p k (decode p k χ) s := by
  let f := MonoidHom.toAdditiveLeft.symm (decode p k χ)
  have hf : IsLocallyConstant f :=
    (IsLocallyConstant.iff_eventually_eq _).mpr (decode_lc p k χ hc)
  have hf' : Unramified s f := by
    intro q hq g hg
    exact decode_zero_of_one χ (loc q g)
      (Classical.byContradiction fun hn => hu q hq ⟨g, hg, hn⟩)
  exact ⟨MonoidHom.toAdditiveLeft (NorthBridge.factor f hf hf'),
    (IsLocallyConstant.iff_eventually_eq _).mp (factor_lc f hf hf'),
    AddMonoidHom.ext fun g => factor_π f hf hf' g.toMul⟩

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (χ : ProfileChar p k) (δ : I → ProfileChar p k)

/-- The sole places where full local matching is required are the old
active places and the bad places, including the coefficient prime. -/
structure LocalSwitches : Prop where
  quiet : ∀ i q, IsRamifiedAt q (δ i) → Quiet E p q
  fixed : ∀ i q, q ∈ (profileOf E p k χ).active ∨ IsBadPrime E p q →
    ∀ g, δ i (loc q g) = 1

def characterSupport : Set Nat.Primes :=
  {q | IsBadPrime E p q ∨ IsRamifiedAt q χ ∨ ∃ i, IsRamifiedAt q (δ i)}

theorem ramification_finite (χ : ProfileChar p k) (hc : IsLocallyConstant χ) :
    {q | IsRamifiedAt q χ}.Finite := by
  refine (eventually_cofinite.mp (unramified_eventually χ hc)).subset ?_
  rintro q ⟨g, hg, hn⟩ h
  exact hn (h g hg)

theorem characterSupport_finite [Fintype I]
    (hc : IsLocallyConstant χ) (ht : ∀ i, IsLocallyConstant (δ i)) :
    (characterSupport E χ δ).Finite := by
  have hb : {q | ¬Ramification.Good E q}.Finite := eventually_cofinite.mp (good_cofinite E)
  have hd := Set.finite_iUnion fun i => ramification_finite (δ i) (ht i)
  refine ((hb.insert p).union ((ramification_finite χ hc).union hd)).subset ?_
  rintro q ((h|h)|h|⟨i, hi⟩)
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩))

theorem LocalSwitches.retained (h : LocalSwitches E χ δ) (q : Nat.Primes)
    (hq : q ∈ characterSupport E χ δ) (hn : ¬Quiet E p q) :
    q ∈ (profileOf E p k χ).active ∨ IsBadPrime E p q := by
  by_cases hb : IsBadPrime E p q
  · exact Or.inr hb
  rcases hq with hq | hq | ⟨i, hi⟩
  · exact (hb hq).elim
  · exact Or.inl ⟨hb, hq, Nat.pos_of_ne_zero (fun he =>
      hn (quiet_iff_width_zero.mpr ⟨hb, he⟩))⟩
  · exact (hn (h.quiet i q hi)).elim

variable [Fintype I] [DecidableEq I]

local notation "K" => Coef.standard p.val k
local notation "ξ" => decode p k χ
local notation "θ" => (fun i => decode p k (δ i))
local notation "N" => p.val ^ (k + 1)
local notation "d₀" => ECPoints.Conductor.Primitive.size E p k (ξ)

/-- Apply the archived joint theorem on the finite support with only quiet
auxiliary primes added. At outside places only inertia was used. -/
theorem geometric_supported (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
    (hc : IsLocallyConstant χ) (ht : ∀ i, IsLocallyConstant (δ i))
    (h : LocalSwitches E χ δ) :
    Higher.Joint E p k (K) (ξ) (total (ξ) (θ)) ∧
      Higher.Geometric E p k (K) (total (ξ) (θ)) (d₀) odd := by
  obtain ⟨s, hs, sub, M, he, hq⟩ := append_quiet E p odd hi
    (characterSupport_finite E χ δ hc ht) 1 (by decide)
  have hp : p ∈ s := sub (Or.inl (Or.inl rfl))
  have good (q : Nat.Primes) (ho : q ∉ s) : Ramification.Good E q :=
    Classical.byContradiction (fun hn => ho (sub (Or.inl (Or.inr hn))))
  obtain ⟨α, hα, eq⟩ := factors_on (s := s) χ hc
    (fun _ ho hr => ho (sub (Or.inr (Or.inl hr))))
  have rest (i : I) : Higher.Factors p k ((θ) i) s :=
    factors_on (δ i) (ht i) (fun _ ho hr => ho (sub (Or.inr (Or.inr ⟨i, hr⟩))))
  choose ψ lcψ heψ using rest
  let Q : Set s := {v | Quiet E p v.val}
  have fixed : ∀ v ∉ Q, ∀ g, ν ψ ((Prime.sites point M).loc v g) = 1 := by
    intro v hv g
    apply (unchanged _ _).mpr
    intro i
    have hmem : v.val ∈ characterSupport E χ δ := by
      have hs' : v.val ∈ characterSupport E χ δ ∪ markedSet M := he ▸ v.property
      exact hs'.resolve_right (fun hm => hv (hq _ hm).2.1)
    exact (Higher.factors_loc p k ((θ) i) (ψ i) (heψ i) v.val g).trans
      (decode_zero_of_one _ _ (h.fixed i v.val (h.retained E χ δ _ hmem hv) g))
  have h0 : M.q₀ ∈ Q := (hq _ (show M.q₀.val ∈ markedSet M from Or.inl rfl)).2.1
  let : Fintype s := hs.fintype
  have hj := Higher.joint E p k hp good (K) α hα M Q ψ lcψ fixed (fun _ hv => hv) odd h0
  have eqβ : Higher.pulled p k α ψ = total (ξ) (θ) := by
    funext e
    apply AddMonoidHom.ext
    intro g
    change total α ψ e (.ofMul (π s g.toMul)) = total (ξ) (θ) e (.ofMul g.toMul)
    rw [total_apply, total_apply]
    exact congrArg₂ (· + ·) (DFunLike.congr_fun eq g)
      (Finset.sum_congr rfl fun i _ => congrArg (e i * ·) (DFunLike.congr_fun (heψ i) g))
  have eqα : Higher.absolute p k α = (ξ) := eq
  rw [eqα, eqβ] at hj
  refine ⟨hj, Higher.integral E p k (K) _ _ odd hj.2.2 ?_⟩
  rw [← eqβ]
  exact Higher.pulled_lc p k α hα ψ lcψ

/-- The simultaneous model and all specializations at the full order. -/
theorem simultaneous_supported (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
    (hc : IsLocallyConstant χ) (ht : ∀ i, IsLocallyConstant (δ i))
    (h : LocalSwitches E χ δ) :
    ∃ Δ : Matrix (Fin (d₀)) (Fin (d₀))
        (GroupRing (CycloRing p k) (Selmer.SwitchRing.Switches I (N))), Δᴴ = -Δ ∧
      Δ.map (Selmer.SwitchRing.residue (Selmer.SwitchRing.Switches I (N)) (K).C.ρ) = 0 ∧
      ∀ e : I → Fin (N), ∃ Y : SkewHerm p k (d₀),
        Y.1 = Δ.map (specialize (K).C.root e) ∧
        ∀ (f : ProfileChar p k) (lc : IsLocallyConstant f),
          total (ξ) (θ) e = decode p k f →
            ECPoints.Conductor.Primitive.Realizes E p k odd f lc Y := by
  obtain ⟨_, Δ, sk, red, all⟩ := geometric_supported E χ δ odd hi hc ht h
  refine ⟨Δ, sk, red, fun e => ?_⟩
  obtain ⟨u, v, _, he⟩ := all e
  refine ⟨⟨_, v, u⟩, rfl, ?_⟩
  intro f lc hf
  rw [hf] at he
  exact he (modelAll E p k (decode p k f) (decode_lc p k f lc))

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.factors_on
#print axioms ECPoints.Conductor.HaarFinite.characterSupport_finite
#print axioms ECPoints.Conductor.HaarFinite.LocalSwitches.retained
#print axioms ECPoints.Conductor.HaarFinite.geometric_supported
#print axioms ECPoints.Conductor.HaarFinite.simultaneous_supported
