import Bridge.NorthMatchedPrimes

/-!
# Choosing a finite family of disjoint matched conductor pairs

One may retain any prescribed first markings and find second markings
with equal restrictions at all old primes. Alternatively all markings
can be chosen individually trivial there. Both constructions avoid an
arbitrary finite additional exclusion set when choosing new primes.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate

open Additive Selmer.Primitive

theorem select_primes {ι : Type*} [Finite ι] (P : ι → Nat.Primes → Prop)
    (freq : ∀ i, ∃ᶠ q in cofinite, P i q) :
    ∃ f : ι → Nat.Primes, Injective f ∧ ∀ i, P i (f i) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨f,hf,h⟩ := ih (fun i => P (e i)) (fun i => freq (e i))
    exact ⟨f ∘ e.symm,hf.comp e.symm.injective,fun i =>
      by simpa only [comp_apply,Equiv.apply_symm_apply] using h (e.symm i)⟩
  | h_empty => exact ⟨PEmpty.elim,fun i => i.elim,fun i => i.elim⟩
  | h_option ih =>
    obtain ⟨f,hf,h⟩ := ih (fun i => P (some i)) (fun i => freq (some i))
    obtain ⟨a,ha,out⟩ := (frequently_cofinite_iff_infinite.mp
      (freq none)).exists_notMem_finite (Set.finite_range f)
    refine ⟨fun i => Option.elim i a f,?_,?_⟩
    · intro i j e
      cases i <;> cases j
      · rfl
      · exact (out ⟨_,e.symm⟩).elim
      · exact (out ⟨_,e⟩).elim
      · exact congrArg some (hf e)
    · rintro (_|i)
      · exact ha
      · exact h i

namespace Mark

structure Data (p : Nat.Primes) where
  q : Nat.Primes
  split : p.val ∣ q.val - 1
  amplitude : (ZMod p)ˣ

namespace Data
variable {p : Nat.Primes} (d : Data p)

def character := eta d.split d.amplitude

def value : Fin p := (ZMod.finEquiv p).symm d.amplitude.val

lemma nonzero : d.value ≠ 0 :=
  fun e => d.amplitude.ne_zero (by
    have h := congrArg (ZMod.finEquiv p) e
    rwa [value,RingEquiv.apply_symm_apply,map_zero] at h)

def restrict {s : Set Nat.Primes} (h : d.q ∈ s) := etaAt d.split d.amplitude h

theorem restrict_lc {s : Set Nat.Primes} (h : d.q ∈ s) :
    LC₁ (𝓝) (fun g => d.restrict h (ofMul g)) :=
  etaAt_lc _ _ _

theorem restrict_loc {s : Set Nat.Primes} (h : d.q ∈ s) (v : Nat.Primes) (g : North.GLoc v) :
    d.restrict h (ofMul (Prime.loc point s v g)) =
      d.character (ofMul (North.loc v g)) := etaAt_loc _ _ _ _ _

theorem char_tau (v : Nat.Primes) :
    d.character (ofMul (North.loc v (North.tau v))) = if v = d.q then d.value else 0 := by
  by_cases hv : v = d.q
  · subst v
    rw [ite_eq_left rfl]
    exact eta_own d.split _
  · rw [ite_eq_right hv]
    exact eta_other d.split _ hv (North.tau_mem _)

theorem char_other {v : Nat.Primes} (hv : v ≠ d.q) (g : North.GLoc v)
    (hg : g ∈ North.inertia v) : d.character (ofMul (North.loc v g)) = 0 :=
  eta_other d.split _ hv hg

def Vanishes (t : Set Nat.Primes) : Prop :=
  ∀ v ∈ t, ∀ j : North.GLoc v, d.character (ofMul (North.loc v j)) = 0

def Matches (d' : Data p) (t : Set Nat.Primes) : Prop :=
  ∀ v ∈ t, ∀ j : North.GLoc v,
    d.character (ofMul (North.loc v j)) = d'.character (ofMul (North.loc v j))

end Data

end Mark

structure Pairs (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (t : Set Nat.Primes) (ι : Type*) where
  first : ι → Mark.Data p
  second : ι → Mark.Data p
  first_inj : Injective (fun i => (first i).q)
  second_inj : Injective (fun i => (second i).q)
  apart : ∀ i j, (first i).q ≠ (second j).q
  first_out : ∀ i, (first i).q ∉ t
  second_out : ∀ i, (second i).q ∉ t
  first_quiet : ∀ i, Quiet E p (first i).q
  second_quiet : ∀ i, Quiet E p (second i).q
  matched : ∀ i, (first i).Matches (second i) t

namespace Pairs

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {t u : Set Nat.Primes} (ht : t.Finite) (hu : u.Finite)
  {ι : Type*} [hι : Finite ι]

include ht hu in
theorem extend (d : ι → Mark.Data p) (inj : Injective (fun i => (d i).q))
    (out : ∀ i, (d i).q ∉ t) (quiet : ∀ i, Quiet E p (d i).q) :
    ∃ B : Pairs E p t ι, B.first = d ∧ ∀ i, (B.second i).q ∉ u := by
  let avoid := u ∪ Set.range (fun i => (d i).q)
  have hf : avoid.Finite := hu.union (Set.finite_range _)
  have h : ∀ᶠ q : Nat.Primes in cofinite, q ∉ avoid :=
    show (avoidᶜᶜ).Finite by simpa only [compl_compl] using hf
  let P := fun (i : ι) (q : Nat.Primes) =>
    q ∉ avoid ∧ q ∉ t ∧ Quiet E p q ∧
      ∃ (e : p.val ∣ q.val - 1) (a : (ZMod p)ˣ), (d i).Matches ⟨q,e,a⟩ t
  have freq : ∀ i, ∃ᶠ q in cofinite, P i q := fun i =>
    ((frequently_matching E p ht (out i) (quiet i) (d i).split
      (d i).amplitude).and_eventually h).mono fun _ H => ⟨H.2,H.1.2⟩
  obtain ⟨f,hf,h⟩ := select_primes P freq
  choose split a ha using fun i => (h i).2.2.2
  let e : ι → Mark.Data p := fun i => ⟨f i,split i,a i⟩
  exact ⟨⟨d,e,inj,hf,fun i j he => (h j).1 (Or.inr ⟨i,he⟩),out,
    fun i => (h i).2.1,quiet,fun i => (h i).2.2.1,ha⟩,rfl,fun i hu => (h i).1 (Or.inl hu)⟩


include ht hu in
theorem choose_zero (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
    (m : ℕ) (hm : 0 < m) (a b : ι → (ZMod p)ˣ) :
    ∃ B : Pairs E p t ι, ∀ i, (B.first i).amplitude = a i ∧ (B.second i).amplitude = b i ∧
      (B.first i).q ∉ u ∧ (B.second i).q ∉ u ∧
      (B.first i).q.val ≡ 1 [MOD m] ∧ (B.second i).q.val ≡ 1 [MOD m] ∧
      (B.first i).Vanishes t ∧ (B.second i).Vanishes t := by
  have h := frequently_zero E p (ht.union hu) odd hi m hm
  obtain ⟨f,hf,prop⟩ := select_primes _ (fun _ : ι × Bool => h)
  choose d hd using fun i => (prop i).2.2.2
  let x : ι → Mark.Data p := fun i => ⟨f (i,false),d (i,false),a i⟩
  let y : ι → Mark.Data p := fun i => ⟨f (i,true),d (i,true),b i⟩
  have hx (i) : (x i).Vanishes t := fun v hv => hd (i,false) (a i) v (Or.inl hv)
  have hy (i) : (y i).Vanishes t := fun v hv => hd (i,true) (b i) v (Or.inl hv)
  refine ⟨⟨x,y,fun i j e => congrArg Prod.fst (hf (a₁ := (i,false)) (a₂ := (j,false)) e),
    fun i j e => congrArg Prod.fst (hf (a₁ := (i,true)) (a₂ := (j,true)) e),
    fun i j e => Bool.false_ne_true (congrArg Prod.snd
      (hf (a₁ := (i,false)) (a₂ := (j,true)) e)),
    fun i h => (prop (i,false)).1 (Or.inl h),fun i h => (prop (i,true)).1 (Or.inl h),
    fun i => (prop (i,false)).2.1,fun i => (prop (i,true)).2.1,
    fun i v hv j => (hx i v hv j).trans (hy i v hv j).symm⟩,?_⟩
  exact fun i => ⟨rfl,rfl,fun h => (prop (i,false)).1 (Or.inr h),
    fun h => (prop (i,true)).1 (Or.inr h),
    (prop (i,false)).2.2.1,(prop (i,true)).2.2.1,hx i,hy i⟩

section Support
omit [Finite ι]
variable {E p} (B : Pairs E p t ι)

def selected : Set Nat.Primes :=
  Set.range (fun i => (B.first i).q) ∪ Set.range (fun i => (B.second i).q)

def support : Set Nat.Primes := t ∪ B.selected

lemma first_selected (i : ι) : (B.first i).q ∈ B.selected := Or.inl ⟨i,rfl⟩

lemma second_selected (i : ι) : (B.second i).q ∈ B.selected := Or.inr ⟨i,rfl⟩

lemma first_mem (i : ι) : (B.first i).q ∈ B.support := Or.inr (B.first_selected i)

lemma second_mem (i : ι) : (B.second i).q ∈ B.support := Or.inr (B.second_selected i)

lemma subset : t ⊆ B.support := Set.subset_union_left

lemma selected_quiet : ∀ q ∈ B.selected, Quiet E p q := by
  rintro q (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact B.first_quiet i
  · exact B.second_quiet i

lemma selected_out : ∀ q ∈ B.selected, q ∉ t := by
  rintro q (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact B.first_out i
  · exact B.second_out i

lemma partition (v : B.support) : v.val ∈ B.selected ↔ v.val ∉ t :=
  ⟨B.selected_out _,fun h => Or.resolve_left v.property h⟩

def marks (i : ι) : Prime.Marks B.support where
  q₀ := ⟨(B.first i).q,B.first_mem i⟩
  q₁ := ⟨(B.second i).q,B.second_mem i⟩
  distinct h := B.apart i i (congrArg Subtype.val h)

lemma selected_marks (i : ι) : markedSet (B.marks i) ⊆ B.selected := by
  rintro _ (rfl|h)
  · exact B.first_selected i
  · exact (show _ = (B.second i).q from h) ▸ B.second_selected i

include ht hι in
theorem finite : B.support.Finite :=
  ht.union ((Set.finite_range _).union (Set.finite_range _))

end Support
end Pairs
end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.Pairs.extend
#print axioms ECPoints.Global.NorthBridge.Pairs.choose_zero
#print axioms ECPoints.Global.NorthBridge.Pairs.marks
