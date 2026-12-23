import MRField.Release.Selmer.ContinuousFibreSpace
import MRField.Release.Selmer.Subcomplex

/-!
# Continuous local conditions in degrees zero to three

Continuity of multiplication and the coefficient action implies continuity of
the first three bar differentials. The ordinary and short local conditions
are subcomplexes in the actual modules of continuous functions.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ContinuousFibre
open Filter Primitive Bar

variable {E V G : Type*} [CommRing E] [AddCommGroup V] [Module E V] [Group G]
  {N : G → Filter G} {L : G →* Module.End E V}

/-- Continuity of multiplication in terms of neighbourhood rectangles. -/
def MulCont (N : G → Filter G) : Prop :=
  ∀ g h, ∀ U ∈ N (g*h), ∃ P ∈ N g, ∃ Q ∈ N h, ∀ a ∈ P, ∀ b ∈ Q, a*b ∈ U

theorem d0_lc (act : LC₁ N L) (x : V) : LC₁ N (d0 L x) := by
  intro g
  exact (act g).mono fun a ha => by simp only [d0,ha]

theorem d1_lc (mul : MulCont N) (act : LC₁ N L) {x : G → V} (hx : LC₁ N x) :
    LC₂ N (d1 L x) := by
  intro g h
  obtain ⟨P,hP,Q,hQ,hpq⟩ := mul g h _ (hx (g*h))
  refine ⟨_,inter_mem (inter_mem (act g) (hx g)) hP,_,inter_mem (hx h) hQ,?_⟩
  intro a ha b hb
  have hab : x (a*b) = x (g*h) := hpq a ha.2 b hb.2
  have hL : L a = L g := ha.1.1
  have hg : x a = x g := ha.1.2
  have hh : x b = x h := hb.1
  simp only [d1,hab,hL,hg,hh]

theorem d2_lc (mul : MulCont N) (act : LC₁ N L) {z : G → G → V} (hz : LC₂ N z) :
    LC₃ N (d2 L z) := by
  intro g h k
  obtain ⟨A,hA,B,hB,ab⟩ := hz g h
  obtain ⟨C,hC,D,hD,cd⟩ := hz h k
  obtain ⟨P,hP,Q,hQ,pq⟩ := hz (g*h) k
  obtain ⟨U,hU,W,hW,uw⟩ := hz g (h*k)
  obtain ⟨M,hM,T,hT,mt⟩ := mul g h P hP
  obtain ⟨Y,hY,Z,hZ,yz⟩ := mul h k W hW
  refine ⟨_,inter_mem (act g) (inter_mem hA (inter_mem hU hM)),
    _,inter_mem hB (inter_mem hC (inter_mem hT hY)),
    _,inter_mem hD (inter_mem hQ hZ),?_⟩
  intro a ha b hb c hc
  have hL : L a = L g := ha.1
  simp only [d2,hL,ab a ha.2.1 b hb.1,cd b hb.2.1 c hc.1,
    pq _ (mt a ha.2.2.2 b hb.2.2.1) c hc.2.1,
    uw a ha.2.2.1 _ (yz b hb.2.2.2 c hc.2.2)]

/-- A positive condition is specified locally by its actual cochain images. -/
structure Positive (L : G →* Module.End E V) (N : G → Filter G) where
  u0 : Submodule E V
  u1 : Submodule E (G → V)
  u2 : Submodule E (G → G → V)
  u3 : Submodule E (G → G → G → V)
  lc1 : ∀ x ∈ u1, LC₁ N x
  lc2 : ∀ z ∈ u2, LC₂ N z
  lc3 : ∀ z ∈ u3, LC₃ N z
  low : ∀ x ∈ u0, d0 L x ∈ u1
  mid : ∀ x ∈ u1, d1 L x ∈ u2
  high : ∀ z ∈ u2, d2 L z ∈ u3

namespace Positive

variable [StarRing E]

def Good (P : Positive L N) (f : Translation.Form E V) (χ : G →* E) : Prop :=
  (∃ U : Submodule E V,
    (∀ g w, w ∈ U → L g w ∈ U) ∧
    (∀ u ∈ U, ∀ w ∈ U, f.pair u w = 0) ∧
    P.u0 ≤ U ∧ (∀ x ∈ P.u1, ∀ g, x g ∈ U) ∧
    (∀ z ∈ P.u2, ∀ g h, z g h ∈ U)) ∨
  (P.u2 = ⊥ ∧ ∀ x ∈ P.u1, ∀ y ∈ P.u1,
    ∃ b, LC₁ N b ∧ s1 χ b = cup11 f L x y)

end Positive

/-- Continuous cochains taking values in a prescribed submodule. -/
def values1 (U : Submodule E V) (N : G → Filter G) : Submodule E (G → V) where
  carrier := {x | LC₁ N x ∧ ∀ g, x g ∈ U}
  zero_mem' := ⟨(c1 E V N).zero_mem, fun _ => U.zero_mem⟩
  add_mem' := fun {_ _} ha hb => ⟨(c1 E V N).add_mem ha.1 hb.1,
    fun g => U.add_mem (ha.2 g) (hb.2 g)⟩
  smul_mem' := fun r _ ha => ⟨(c1 E V N).smul_mem r ha.1,
    fun g => U.smul_mem r (ha.2 g)⟩

def values2 (U : Submodule E V) (N : G → Filter G) : Submodule E (G → G → V) where
  carrier := {x | LC₂ N x ∧ ∀ g h, x g h ∈ U}
  zero_mem' := ⟨(c2 E V N).zero_mem, fun _ _ => U.zero_mem⟩
  add_mem' := fun {_ _} ha hb => ⟨(c2 E V N).add_mem ha.1 hb.1,
    fun g h => U.add_mem (ha.2 g h) (hb.2 g h)⟩
  smul_mem' := fun r _ ha => ⟨(c2 E V N).smul_mem r ha.1,
    fun g h => U.smul_mem r (ha.2 g h)⟩

def values3 (U : Submodule E V) (N : G → Filter G) : Submodule E (G → G → G → V) where
  carrier := {x | LC₃ N x ∧ ∀ g h k, x g h k ∈ U}
  zero_mem' := ⟨(c3 E V N).zero_mem, fun _ _ _ => U.zero_mem⟩
  add_mem' := fun {_ _} ha hb => ⟨(c3 E V N).add_mem ha.1 hb.1,
    fun g h k => U.add_mem (ha.2 g h k) (hb.2 g h k)⟩
  smul_mem' := fun r _ ha => ⟨(c3 E V N).smul_mem r ha.1,
    fun g h k => U.smul_mem r (ha.2 g h k)⟩


namespace Positive

/-- The full continuous subcomplex on a stable line or submodule. -/
def ordinary (mul : MulCont N) (act : LC₁ N L)
    (U : Submodule E V) (stable : ∀ g w, w ∈ U → L g w ∈ U) : Positive L N where
  u0 := U
  u1 := values1 U N
  u2 := values2 U N
  u3 := values3 U N
  lc1 := fun _ h => h.1
  lc2 := fun _ h => h.1
  lc3 := fun _ h => h.1
  low := fun x hx => ⟨d0_lc act x,fun g => U.sub_mem (stable g x hx) hx⟩
  mid := fun _ hx => ⟨d1_lc mul act hx.1,fun g h =>
    U.add_mem (U.sub_mem (stable g _ (hx.2 h)) (hx.2 (g*h))) (hx.2 g)⟩
  high := fun _ hz => ⟨d2_lc mul act hz.1,fun g h k =>
    U.sub_mem (U.add_mem (U.sub_mem (stable g _ (hz.2 h k)) (hz.2 (g*h) k))
      (hz.2 g (h*k))) (hz.2 g h)⟩

theorem ordinary_good [StarRing E] (mul : MulCont N) (act : LC₁ N L)
    (U : Submodule E V) (stable : ∀ g w, w ∈ U → L g w ∈ U)
    (f : Translation.Form E V) (χ : G →* E)
    (iso : ∀ x ∈ U, ∀ y ∈ U, f.pair x y = 0) :
    (ordinary mul act U stable).Good f χ :=
  Or.inl ⟨U,stable,iso,le_rfl,fun _ h => h.2, fun _ h => h.2⟩

section Short
variable {P Q : Type*} [AddCommGroup P] [Module E P] [AddCommGroup Q] [Module E Q]
  (a : P →ₗ[E] V) (b : Q →ₗ[E] (G → V)) (δ : P →ₗ[E] Q)
  (lc : ∀ y, LC₁ N (b y)) (chain : ∀ x, d0 L (a x) = b (δ x))
  (closed : ∀ y, d1 L (b y) = 0)

/-- The image of a two-term positive complex, with no positive terms
in degree two or higher. -/
def short : Positive L N where
  u0 := LinearMap.range a
  u1 := LinearMap.range b
  u2 := ⊥
  u3 := ⊥
  lc1 := by rintro _ ⟨y,rfl⟩; exact lc y
  lc2 := by
    intro z hz
    rw [(Submodule.mem_bot E).mp hz]
    exact (c2 E V N).zero_mem
  lc3 := by
    intro z hz
    rw [(Submodule.mem_bot E).mp hz]
    exact (c3 E V N).zero_mem
  low := by rintro _ ⟨x,rfl⟩; exact ⟨δ x,(chain x).symm⟩
  mid := by rintro _ ⟨y,rfl⟩; exact (Submodule.mem_bot E).mpr (closed y)
  high := by
    intro z hz
    rw [(Submodule.mem_bot E).mp hz]
    apply (Submodule.mem_bot E).mpr
    funext g h k
    simp [d2]

theorem short_good [StarRing E] (f : Translation.Form E V) (χ : G →* E)
    (exactness : ∀ x y, ∃ z, LC₁ N z ∧ s1 χ z = cup11 f L (b x) (b y)) :
    (short a b δ lc chain closed).Good f χ := by
  refine Or.inr ⟨rfl,?_⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact exactness x y

end Short

/-- A silent place has zero positive complex. -/
def silent (L : G →* Module.End E V) (N : G → Filter G) : Positive L N where
  u0 := ⊥
  u1 := ⊥
  u2 := ⊥
  u3 := ⊥
  lc1 := by
    intro z hz
    rw [(Submodule.mem_bot E).mp hz]
    exact (c1 E V N).zero_mem
  lc2 := by
    intro z hz
    rw [(Submodule.mem_bot E).mp hz]
    exact (c2 E V N).zero_mem
  lc3 := by
    intro z hz
    rw [(Submodule.mem_bot E).mp hz]
    exact (c3 E V N).zero_mem
  low := by
    intro z hz
    rw [(Submodule.mem_bot E).mp hz]
    apply (Submodule.mem_bot E).mpr
    funext g
    simp [d0]
  mid := by
    intro z hz
    rw [(Submodule.mem_bot E).mp hz]
    apply (Submodule.mem_bot E).mpr
    funext g h
    simp [d1]
  high := by
    intro z hz
    rw [(Submodule.mem_bot E).mp hz]
    apply (Submodule.mem_bot E).mpr
    funext g h k
    simp [d2]

theorem silent_good [StarRing E] (L : G →* Module.End E V) (N : G → Filter G)
    (f : Translation.Form E V) (χ : G →* E) : (silent L N).Good f χ := by
  refine Or.inl ⟨⊥,?_,?_,le_rfl,?_,?_⟩
  · intro g w hw
    rw [(Submodule.mem_bot E).mp hw,map_zero]
    exact Submodule.zero_mem _
  · intro x hx y _
    rw [(Submodule.mem_bot E).mp hx]
    exact f.zero_left y
  · intro x hx g
    rw [(Submodule.mem_bot E).mp hx]
    exact Submodule.zero_mem _
  · intro x hx g h
    rw [(Submodule.mem_bot E).mp hx]
    exact Submodule.zero_mem _

end Positive
end Selmer.ContinuousFibre

#print axioms Selmer.ContinuousFibre.d2_lc
#print axioms Selmer.ContinuousFibre.Positive.ordinary_good
#print axioms Selmer.ContinuousFibre.Positive.short_good
#print axioms Selmer.ContinuousFibre.Positive.silent_good
