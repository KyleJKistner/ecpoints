import MRField.RetainedAction

/-! # The retained support and the fixed cost of omitted conductor primes -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m n : ℕ} [hp : Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {E : Character k → Prop}

namespace Experiment
open Symbols Finset
open scoped BigOperators
open Ambient Orbit
variable {s' : Setup h (p^(m+1))} {c' : Atom (Arch.number k) (p^(m+1)) → A}
    (e : Experiment s' c' E x U a b i J ε) (hj : Sum.inr (j,none) ∈ e.T)
    {d l : ℕ} (hd : d < m+1) (V : SAV.AbVar k)
local notation "slots" => e.Retained (e.entry hj)
local notation "pairs" => e.Decorated (e.entry hj)
local notation "q₀" => p^(m+1)

structure Places (k : Type) [Field k] [NumberField k] (n : ℕ) where
  point : Atom (Arch.number k) n → Marked
  atPoint : ∀ v, Ambient.site k (point v) = v.1

def defaultPlaces (k : Type) [Field k] [NumberField k] (n : ℕ) : Places k n :=
  ⟨fun x => placeMark x.1,fun _ => site_mark _⟩

variable (μ : Places k (p^(m+1)))
  (z : ∀ v, e.Decorated (e.entry hj) v)
  (w : e.Slot (e.entry hj))

def point (u : slots) := μ.point (z u).1.val
def useSite (d : ℕ) (u : slots) := enabled V p m d (z u).1.val

def positions (V : SAV.AbVar k) (d : ℕ) (μ : Places k q₀) (z : ∀ u, pairs u)
    (r : Finset slots) : Finset Marked :=
  (r.filter (e.useSite hj V z d)).image (e.point hj μ z)

def realization := e.extend (e.entry hj) (e.atoms hj z) w

theorem site_of (u : slots) :
    e.site (e.realization hj z w) u.val = (z u).1.val.1 := by
  unfold realization site
  rw [e.extend_away _ _ _ u]
  rfl

theorem point_inj :
    Function.Injective (Ambient.site k ∘ e.point hj μ z) := by
  let w := Classical.choice (e.options (e.entry hj)).1
  intro u v he
  have h := e.distinct_sites (e.realization hj z w)
  apply Subtype.ext
  apply h
  rw [e.site_of hj z w u,e.site_of hj z w v]
  simpa only [Function.comp_apply,point,μ.atPoint] using he

theorem points_suitable (u : slots) :
    suitable V (e.projected hj hd (e.realization hj z w)) (e.point hj μ z u) ↔
    e.useSite hj V z d u := by
  have h := e.enabled_iff hj hd V (e.realization hj z w) u.val
    (e.point hj μ z u) ((μ.atPoint _).trans (e.site_of hj z w u).symm)
  unfold realization at h
  rwa [e.extend_away _ _ _ u] at h

def omitted (V : SAV.AbVar k) (hd : d < m+1) (z : ∀ v, pairs v)
    (w : e.Slot (e.entry hj)) :=
  keep V (e.projected hj hd (e.realization hj z w))
    (insert (placeMark w.val.1) (s'.S.image placeMark))

theorem omitted_bound :
    (e.omitted hj V hd z w).card ≤ s'.S.card + 1 :=
  (card_filter_le _ _).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))

theorem drawn : e.realization hj z w (e.entry hj) = w :=
  congrArg Prod.fst ((Equiv.piSplitAt (e.entry hj) e.Slot).apply_symm_apply (w,e.atoms hj z))

theorem cover_sites :
    Covers V (e.projected hj hd (e.realization hj z w))
      (e.positions hj V d μ z univ ∪ e.omitted hj V hd z w) := by
  let x := e.realization hj z w
  let φ := e.projected hj hd x
  have ha : ∀ v ∈ e.positions hj V d μ z univ, suitable V φ v := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact (e.points_suitable hj hd V μ z w u).mpr (mem_filter.mp hu).2
  refine ⟨fun v hv => (mem_union.mp hv).elim (ha v) (fun hh => (mem_filter.mp hh).2),?_⟩
  intro v hv
  have missing (h : Ambient.site k v ∈ s'.S ∨ Ambient.site k v = w.val.1) :
      placeMark (Ambient.site k v) ∈ e.omitted hj V hd z w := by
    apply mem_filter.mpr
    refine ⟨?_,transport_suitable (site_mark _).symm hv⟩
    rcases h with h|h
    · exact mem_insert_of_mem (mem_image_of_mem _ h)
    rw [h]
    exact mem_insert_self _ _
  by_cases h : Ambient.site k v ∈ s'.S
  · exact ⟨_,mem_union_right _ (missing (Or.inl h)),(site_mark _).symm⟩
  have hm := layer_site (e.character x) v (projected_order _ (e.exact_order x hj) hd) hv
  obtain ⟨t,ht⟩ := (e.place_read x _).mp (mem_sdiff.mpr ⟨hm,h⟩)
  by_cases h' : t = e.entry hj
  · subst t
    unfold site x at ht
    rw [e.drawn hj z w] at ht
    exact ⟨_,mem_union_right _ (missing (Or.inr ht.symm)),(site_mark _).symm⟩
  let u : slots := ⟨t,h'⟩
  have he : Ambient.site k v = Ambient.site k (e.point hj μ z u) :=
    ht.symm.trans ((e.site_of hj z w u).trans (μ.atPoint _).symm)
  have hn := (e.points_suitable hj hd V μ z w u).mp (transport_suitable he hv)
  exact ⟨_,mem_union_left _ (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩),he⟩

end Experiment
end Sampling
end MRField

#print axioms MRField.Sampling.Experiment.cover_sites
