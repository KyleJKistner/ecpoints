import Bridge.DetectionClasses

/-!
# Detection in the restricted global group for an enlarged support

The support is a set of rational primes. Its finite places in K are
all retained, with no Galois assumption on K. The Kummer subspace has
dimension number of retained places plus half the absolute degree.
The chosen point above each retained place already detects this space.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
namespace ECPoints.Global.Detection
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open Selmer Selmer.Primitive Selmer.Bar Filter Topology Function
open Multiplicative NumberField
open scoped Classical
variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ}
  [Fact p.Prime] {s : Set Nat.Primes}
local notation "k" => ZMod p

variable (fix : ∀ g, tateLine K p g = 1) (hp : (⟨p,Fact.out⟩ : Nat.Primes) ∈ s)
local notation "S" => support K s
local notation "Γ" => GKS S
local notation "π" => QuotientGroup.mk' (ramKernel S)
local notation "U" => SUnits K s
local notation "X" => Z (trivR k (GKS S))

lemma power_of_zero {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
    (a : Kˣ) (h : ∀ g, Kummer.cocycle p a (resK K ι g) = 0) :
    ∃ u, u^p = (Place.fin (finPlace K ι)).algebraUnits a := by
  obtain ⟨x,hx,e⟩ := LocalCyclic.global_rep p ι a
  have hm : x ∈ (LocalCyclic.embedUnit K ι).range := by
    rw [LocalCyclic.embedUnit_range]
    intro g hg
    let j : localGal K ι := ⟨g,hg⟩
    have hz : (LocalCyclic.globalCycle p ι a).val j = 0 := h j
    have he := e j
    rw [hz,show LocalCyclic.μ ι (0 : k) = 1 by
      apply Units.ext
      change ι (tateChar p 0) = 1
      rw [AddChar.map_zero_eq_one,map_one]] at he
    exact congrArg Units.val (div_eq_one.mp he.symm)
  obtain ⟨u,hu⟩ := hm
  exact ⟨u,LocalCyclic.embedUnit_injective K ι (by rw [map_pow,hu,hx])⟩

lemma power_point (v : FinPlace K) (a : Kˣ)
    (h : ∀ g, Kummer.cocycle p a (resK K (pointAt v) g) = 0) :
    ∃ u, u ^ p = (Place.fin v).algebraUnits a := by
  have he := power_of_zero (pointAt v) a h
  rwa [finPlace_pointAt] at he

include fix in
lemma detects_finite (odd : 2 < p) (det : CFT.Kummer.Detects K p s) (a : U)
    (loc : ∀ v : S, ∃ u, u^p = (Place.fin v.val).algebraUnits a.val) :
    ∃ u, u^p = a := by
  apply det a
  have h (v : Arith.places K s) : ∃ u, u^p = v.val.algebraUnits a.val := by
    rcases v with ⟨v | v,hv⟩
    · exact Place.Infinity.exists_pow v _ (Place.Infinity.sign_complex (all_complex fix odd v) _)
        (NeZero.ne p)
    · exact loc ⟨v,hv⟩
  choose y hy using h
  exact ⟨y,funext hy⟩

lemma detect (odd : 2 < p) (det : CFT.Kummer.Detects K p s)
    (z : space fix hp)
    (hz : ∀ v : S, ∀ g, z.val.val (Procyclic.quotientLoc S (pointAt v.val) g) = 0) :
    z = 0 := by
  obtain ⟨a,ha⟩ := (space_mem fix hp _).mp z.property
  have hs (v : S) : ∃ u, u^p = (Place.fin v.val).algebraUnits a.val := by
    apply power_point
    intro g
    rw [← cycle_apply fix hp a,ha]
    exact hz v g
  have ha' : a ∈ (family fix hp).ker := by
    rw [family_ker]
    exact detects_finite fix odd det a hs
  exact Subtype.ext (ha.symm.trans (show cycle fix hp a = 0 from ha'))

attribute [local instance] Cyclic.reciprocity

include fix in
lemma enlarge (hs : s.Finite) :
    ∃ t : Set Nat.Primes, t.Finite ∧ s ⊆ t ∧ (⟨p,Fact.out⟩ : Nat.Primes) ∈ t ∧
      Idele.Clears K t ∧ CFT.Kummer.Detects K p t := by
  obtain ⟨r,hr,hc⟩ := Idele.exists_clears K
  obtain ⟨ζ,hζ⟩ := primitive fix
  let b : Nat.Primes := ⟨p,Fact.out⟩
  let r' := insert b (s ∪ r)
  have hr' : r'.Finite := (hs.union hr).insert b
  have hc' : Idele.Clears K r' := hc.mono
    (Set.Subset.trans Set.subset_union_right (Set.subset_insert _ _))
  obtain ⟨t,ht,le,det⟩ := CFT.Kummer.exists_detects hζ hr' hc'
  exact ⟨t,ht,(Set.Subset.trans Set.subset_union_left (Set.subset_insert _ _)).trans le,
    le (Set.mem_insert _ _),hc'.mono le,det⟩

include fix in
theorem detected (odd : 2 < p) (hs : s.Finite) :
    ∃ t : Set Nat.Primes, t.Finite ∧ s ⊆ t ∧ (⟨p,Fact.out⟩ : Nat.Primes) ∈ t ∧
      Idele.Clears K t ∧
      ∃ W : Submodule k (Z (trivR k (GKS (support K t)))),
        Finite W ∧ Module.finrank k W = Nat.card (support K t) + Module.finrank ℚ K / 2 ∧
        ∀ a : W, (∀ v : support K t, ∀ g,
          a.val.val (Procyclic.quotientLoc (support K t) (pointAt v.val) g) = 0) → a = 0 := by
  obtain ⟨t,ht,le,mem,hc,det⟩ := enlarge fix hs
  exact ⟨t,ht,le,mem,hc,space fix mem,space_finite fix mem ht,
    space_rank fix mem odd ht,detect fix mem odd det⟩

end ECPoints.Global.Detection
#print axioms ECPoints.Global.Detection.detected
