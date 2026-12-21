import Bridge.NorthProfile

/-!
# The prime switch construction with exactly the paper's matching set

Use a fixed baseline on the full absolute group. Add both members of
each pair to its support. Include every previously ramified silent
site in the zero local conditions, so no matching equation is imposed
there. Equality of the two Frobenius values at each retained site
suffices. The baseline need not be a product decomposition supplied by
a conductor theorem.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate
open Additive Selmer.Primitive
open Selmer Selmer.SwitchRing.Frame.Arithmetic
open MarkedData
open scoped Fin.CommRing

namespace Mark.Data
variable {p : Nat.Primes} (a b : Data p) {t : Set Nat.Primes}

theorem matches_iff_frob (ha : a.q ∉ t) (hb : b.q ∉ t) :
    a.Matches b t ↔ ∀ q ∈ t,
      a.character (ofMul (Frob q)) = b.character (ofMul (Frob q)) := by
  refine ⟨fun h q hq => h q hq (North.frob q),fun h q hq j => ?_⟩
  refine Mark.local_of_frob (Mark.eta_lc a.split a.amplitude)
    (Mark.eta_lc b.split b.amplitude) ?_ (h q hq) j
  intro g hg
  exact (a.char_other (fun e => ha (e ▸ hq)) g hg).trans
    (b.char_other (fun e => hb (e ▸ hq)) g hg).symm

end Mark.Data

namespace PrimeSwitch
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {ι : Type}
  (α : Additive North.GQ →+ Fin p.val)

/-- The two Frobenius evaluations at the retained primes suffice,
even when the retained prime lies over the coefficient prime. -/
def fromEvaluations (a b : ι → Mark.Data p)
    (ia : Injective (fun i => (a i).q)) (ib : Injective (fun i => (b i).q))
    (ab : ∀ i j, (a i).q ≠ (b j).q)
    (qa : ∀ i, Quiet E p (a i).q) (qb : ∀ i, Quiet E p (b i).q)
    (same : ∀ i, ∀ q ∈ retained p α E,
      (a i).character (ofMul (Frob q)) = (b i).character (ofMul (Frob q))) :
    Pairs E p (retained p α E) ι where
  first := a
  second := b
  first_inj := ia
  second_inj := ib
  apart := ab
  first_out i := quiet_out p α E (qa i)
  second_out i := quiet_out p α E (qb i)
  first_quiet := qa
  second_quiet := qb
  matched i := ((a i).matches_iff_frob (b i) (quiet_out p α E (qa i))
    (quiet_out p α E (qb i))).mpr (same i)

variable (lc : LC₁ (𝓝) (fun g => α (ofMul g)))
  (B : Pairs E p (retained p α E) ι)

def full : Set Nat.Primes := sites p α E ∪ B.selected

lemma enlarge : B.support ⊆ full α B :=
  Set.union_subset_union_left _ (retained_le p α E)

lemma p_full : p ∈ full α B := enlarge α B (B.subset (p_mem p α E))

lemma good_out (q : Nat.Primes) (h : q ∉ full α B) : Ramification.Good E q :=
  by_contra fun hn => h (Or.inl (Or.inl (Or.inr hn)))

def silent : Set (full α B) := {v | v.val ∉ retained p α E}

lemma is_quiet (v : full α B) (hv : v ∈ silent α B) : Quiet E p v.val := by
  rcases v.property with h | h
  · exact quiet_of_out p α E h hv
  · exact B.selected_quiet v.val h

lemma retained_iff (q : Nat.Primes) :
    q ∈ retained p α E ↔ ∃ hq : q ∈ full α B, (⟨q,hq⟩ : full α B) ∉ silent α B :=
  ⟨fun h => ⟨enlarge α B (B.subset h),fun hv => hv h⟩,
    fun ⟨_,h⟩ => by_contra fun hn => h hn⟩

def marks (i : ι) : Prime.Marks (full α B) where
  q₀ := ⟨(B.first i).q,enlarge α B (B.first_mem i)⟩
  q₁ := ⟨(B.second i).q,enlarge α B (B.second_mem i)⟩
  distinct he := B.apart i i (congrArg Subtype.val he)

def raw : North.GQ →* Multiplicative (Fin p.val) :=
  MonoidHom.toAdditiveLeft.symm α

include lc in
lemma raw_lc : IsLocallyConstant (raw α) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr lc

lemma allowed : Unramified (full α B) (raw α) := by
  intro q hq j hj
  change α (ofMul (North.loc q j)) = 0
  exact by_contra fun hn => hq (Or.inl (Or.inr
    ((ramified_iff p α q).mpr ⟨j,hj,hn⟩)))

def base : Additive (GKS (supQ (full α B))) →+ Fin p.val :=
  MonoidHom.toAdditiveLeft (factor (raw α) (raw_lc α lc) (allowed α B))

lemma base_lc : LC₁ (𝓝) (fun g => base α lc B (ofMul g)) :=
  (IsLocallyConstant.iff_eventually_eq _).mp (factor_lc (raw α) (raw_lc α lc) (allowed α B))

lemma base_eq : Signed.absolute p (base α lc B) = α :=
  AddMonoidHom.ext fun g => factor_π (raw α) (raw_lc α lc) (allowed α B) g.toMul

def shift (i : ι) : Additive (GKS (supQ (full α B))) →+ Fin p.val :=
  (B.delta i).comp (MonoidHom.toAdditive (Prime.project (enlarge α B)))

lemma shift_lc (i : ι) : LC₁ (𝓝) (fun g => shift α B i (ofMul g)) :=
  fun g => ((projection_quotient (includePlaces (enlarge α B))).continuous.tendsto g).eventually
    (B.delta_lc i _)

lemma shift_eq (i : ι) :
    Signed.absolute p (shift α B i) = (B.second i).character - (B.first i).character := by
  refine AddMonoidHom.ext fun g => ?_
  change B.delta i (ofMul (π B.support g.toMul)) = _
  rw [Pairs.delta,AddMonoidHom.sub_apply,Pairs.right,Pairs.left,
    Mark.Data.restrict,Mark.Data.restrict,Mark.etaAt_π,Mark.etaAt_π]
  rfl

lemma shift_vanishes (i : ι) (v : full α B) (hv : v ∉ silent α B)
    (j : North.GLoc v.val) :
    shift α B i (ofMul (Prime.loc point (full α B) v.val j)) = 0 :=
  B.delta_loc i (v := v.val) (by_contra fun hn => hv hn) j

lemma fixed (i : ι) (v : full α B) (hv : v ∉ silent α B)
    (j : North.GLoc v.val) :
    ν (shift α B) ((Prime.sites point (marks α B i)).loc v j) = 1 :=
  (unchanged _ _).mpr fun l => shift_vanishes α B l v hv j

variable [Fintype ι]

include lc in
lemma full_finite : (full α B).Finite :=
  (sites_finite p α lc E).union ((Set.finite_range _).union (Set.finite_range _))

def input (i : ι) : SwitchInput E p ι where
  s := full α B
  fs := (full_finite α lc B).fintype
  hp := p_full α B
  good := good_out α B
  M := marks α B i
  quiet := silent α B
  h0 := B.first_out i
  h1 := B.second_out i
  p_out := fun h => h (p_mem p α E)
  hquiet := is_quiet α B
  χ := base α lc B
  ψ := shift α B
  lc := base_lc α lc B
  lcψ := shift_lc α B
  fixed := fixed α B i

def difference (i : ι) := (B.second i).character - (B.first i).character

def changed (e : ι → Fin p.val) : Additive North.GQ →+ Fin p.val :=
  total α (difference α B) e

theorem changed_apply (e : ι → Fin p.val) (g : North.GQ) :
    changed α B e (ofMul g) = α (ofMul g) +
      ∑ i, e i * ((B.second i).character (ofMul g) - (B.first i).character (ofMul g)) := by
  rw [changed,total_apply]
  rfl

theorem changed_eq (i : ι) (e : ι → Fin p.val) :
    SwitchInput.specializations E p (input α lc B i) e = changed α B e := by
  refine AddMonoidHom.ext fun g => ?_
  change total (base α lc B) (shift α B) e (ofMul (π (full α B) g.toMul)) =
    changed α B e (ofMul g.toMul)
  rw [changed,total_apply,total_apply]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl (fun j _ => congrArg (e j * ·) ?_))
  · exact DFunLike.congr_fun (base_eq α lc B) g
  · exact DFunLike.congr_fun (shift_eq α B j) g

theorem changed_at_retained (e : ι → Fin p.val) {q : Nat.Primes}
    (hq : q ∈ retained p α E) (g : North.GLoc q) :
    changed α B e (ofMul (North.loc q g)) = α (ofMul (North.loc q g)) := by
  rw [changed_apply,Finset.sum_eq_zero,add_zero]
  intro i _
  rw [B.matched i q hq g,sub_self,mul_zero]

theorem changed_lc (e : ι → Fin p.val) (h : LC₁ (𝓝) (fun g => α (ofMul g))) :
    LC₁ (𝓝) (fun g => changed α B e (ofMul g)) := by
  intro g
  have ha : ∀ᶠ x in 𝓝 g, ∀ i, (B.first i).character (ofMul x) =
      (B.first i).character (ofMul g) := eventually_all.mpr fun i =>
    Mark.eta_lc (B.first i).split (B.first i).amplitude g
  have hb : ∀ᶠ x in 𝓝 g, ∀ i, (B.second i).character (ofMul x) =
      (B.second i).character (ofMul g) := eventually_all.mpr fun i =>
    Mark.eta_lc (B.second i).split (B.second i).amplitude g
  filter_upwards [h g,ha,hb] with x he hx hy
  rw [changed_apply,changed_apply,he]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by rw [hx,hy])

open Selmer KummerPreimage Signed ResidualRows

theorem baseline (i : ι) : Signed.absolute p (input α lc B i).χ = α := base_eq α lc B

local notation "C₀" => Multiplicative (ZMod (p.val ^ (0+1)))

include lc in
theorem same_profile (i : ι) (e : ι → Fin p.val) {A : Sort*}
    (mk : Package E p (C₀) A) :
    profile E p mk (level p (changed α B e)) = profile E p mk (level p α) := by
  have h := SwitchInput.match_profile E p (input α lc B i) e mk
  rw [changed_eq,baseline] at h
  exact h

variable [DecidableEq ι] (odd : 2 < p.val)

/-- The simultaneous arithmetic conclusion for the actual old baseline.
Only the retained places are matched. The first and second inertia
hypotheses are unnecessary for the presentation itself. -/
theorem simultaneous (i : ι) :
    let D := input α lc B i
    (∀ e, SwitchInput.specializations E p D e = changed α B e) ∧
    (∀ e, tupleSel E p (changed α B e) = tupleSel E p α) ∧
    Finite (tupleSel E p α) ∧
    Nonempty (GlobalSelmer (SwitchInput.residualDiagram E p D (Coef.prime p.val)) ≃ₗ[ZMod p]
      tupleSel E p α) ∧ SwitchInput.AllLevels E p D odd := by
  let D := input α lc B i
  have he : Signed.absolute p D.χ = α := baseline α lc B i
  refine ⟨changed_eq α lc B i,?_,he ▸ SwitchInput.finite_residual E p D odd,
    ⟨(SwitchInput.selmerEquiv E p D odd (Coef.prime p.val)).trans (LinearEquiv.ofEq _ _ (congrArg (tupleSel E p) he))⟩,
    SwitchInput.all_levels E p D odd⟩
  intro e
  rw [← changed_eq α lc B i e]
  exact (SwitchInput.constant_residual E p D odd e).trans
    (congrArg (tupleSel E p) he)

end PrimeSwitch
end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.Mark.Data.matches_iff_frob
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.fromEvaluations
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.retained_iff
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.changed_eq
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.same_profile
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.simultaneous
