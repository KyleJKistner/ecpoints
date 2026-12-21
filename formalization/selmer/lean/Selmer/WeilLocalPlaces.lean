import Selmer.WeilLocalFixed
import Selmer.GeoPositive
import Selmer.BaselineControl

/-!
# Geometric Kummer and silent places in a common baseline

A place supplies one chart and one divisible local subgroup. The lower
bound for the positive dimension uses the ordinary fixed space and the
number of free Kummer generators. Neither finite specializations nor
switch characters occur in the choice of the local subgroup.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.WeilLocal
open Filter Primitive Bar ContinuousFibre KummerControl KummerPreimage
open SwitchRing Boundary Normalize ResidualRows

variable {S Γ G A ι : Type*} [CommRing S] [StarRing S]
  [CommGroup G] [Fintype G] [DecidableEq G] [Group Γ] [Fintype ι] [DecidableEq ι]
  {sites : Sites Γ A} {N : Γ → Filter Γ} {O : ∀ v, sites.D v → Filter (sites.D v)}
  {a : Γ →* Matrix ι ι S} {ν : Γ →* G} {Q : FixedDiagram sites N O a ν}
  {k V : Type*} [Field k] [StarRing k] [AddCommGroup V] [Module k V]
  {L₀ : Γ →* Module.End k V} {D : Diagram sites L₀ N O}
  {p : (ι → GroupRing S G) →+ V}
  {f' : Translation.Form (GroupRing S G) (ι → GroupRing S G)} {χ' : Γ →* GroupRing S G}
  {f₀ : Translation.Form k V} {χ₀ : Γ →* k}
  {red : Chart.Transition p f' χ' f₀ χ₀ (universal a ν) L₀}
  {R : Type} [CommRing R] {π : R} {fR : R →+* S} {m : ℕ}
  {Y : Type*} [AddCommGroup Y] [Module R Y]
  {Δ : Layers a ν L₀ N π m fR Y}

/-- Outputs used by the baseline argument and by the Euler comparison. -/
structure Place (Q : FixedDiagram sites N O a ν) (D : Diagram sites L₀ N O)
    (red : Chart.Transition p f' χ' f₀ χ₀ (universal a ν) L₀)
    (Δ : Layers a ν L₀ N π m fR Y) (v : A) (e : ℕ) where
  condition : Submodule R (FibreSubgroup.H1 (Δ.action.comp (sites.loc v)) (O v))
  check : Rule (Δ.seq.restrict (sites.loc v)) (Q.base.pos v) condition
  divisible : ∀ x ∈ condition, ∃ y ∈ condition, π • y = x
  silent : ¬ (∀ g, ν (sites.loc v g) = 1) → ∀ w, (∀ g, L₀ (sites.loc v g) w = w) → w = 0
  chart : Chart p (RingHom.ker red.ρ) f' (χ'.comp (sites.loc v)) f₀
    (χ₀.comp (sites.loc v)) (Q.source.pos v) (D.pos v)
  rank : Module.finrank k (LinearMap.ker (FibreSubgroup.principal (L₀.comp (sites.loc v)))) +
    e ≤ Module.finrank k (positiveAt D v)

namespace Place

variable (Q D red Δ) (v : A)

omit [StarRing S] in
private theorem extend_zero {Z T : Type*} [AddCommGroup Z] [Module S Z]
    [AddCommGroup T] [Module (GroupRing S G) T] (i : Z →+ T) :
    ConstantPositive.extend (GroupRing S G) i (⊥ : Submodule S Z) = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  dsimp only
  rw [(Submodule.mem_bot S).mp x.property,map_zero]
  exact Submodule.zero_mem _

omit [StarRing S] in
theorem source_silent (base : Q.base.pos v = Positive.silent _ _) :
    Q.source.pos v = Positive.silent _ _ := by
  have eq : Q.source.pos v =
      ConstantPositive.positive (embed G) (Q.base.pos v) (Or.inr base) := rfl
  rw [eq]
  have z : ∀ (P : Positive ((specialized a ν 1).comp (sites.loc v)) (O v))
    (h : P = Positive.silent _ _),
    ConstantPositive.positive (H := (universal a ν).comp (sites.loc v))
      (embed G) P (Or.inr h) = Positive.silent _ _ := by
    rintro _ rfl
    simp only [ConstantPositive.positive,Positive.silent,extend_zero]
  exact z _ base

/-- Vanishing of residual invariants deals also with a silent place
where the switch action is nontrivial. -/
def zero (base : Q.base.pos v = Positive.silent _ _)
    (res : D.pos v = Positive.silent _ _)
    (fixed : ∀ w, (∀ g, L₀ (sites.loc v g) w = w) → w = 0) :
    Place Q D red Δ v 0 where
  condition := ⊥
  check := Or.inl (Or.inr ⟨base,rfl,
    fixed_of_residue (L := Δ.action.comp (sites.loc v)) (L₀ := L₀.comp (sites.loc v))
      fixed Δ.primary Δ.i Δ.inj (fun g => Δ.act (sites.loc v g)) (fun x => (Δ.tors x).mp)⟩)
  divisible := by
    intro x hx
    exact ⟨0,Submodule.zero_mem _,(smul_zero _).trans ((Submodule.mem_bot R).mp hx).symm⟩
  silent := fun _ => fixed
  chart := by
    rw [source_silent Q v base,res]
    exact Chart.silent _ _ _ _ _ _ _ _ _ fixed
  rank := by
    have ker : LinearMap.ker (FibreSubgroup.principal (L₀.comp (sites.loc v))) = ⊥ := by
      apply bot_unique
      intro w hw
      exact (Submodule.mem_bot k).mpr (fixed w fun g =>
        sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hw) g))
    rw [ker,finrank_bot,zero_add]
    exact Nat.zero_le _

section Geometric
variable [Finite S] [StarRing R] [IsDomain R] [CharZero R] [WfDvdMonoid R]
  {T Z' : Type} [AddCommGroup T] [Module R T] [AddCommGroup Z']
  {L : sites.D v →* Module.End R T} {M : sites.D v →* AddMonoid.End Z'}
  {W : Tower π L (O v) M} {f : Translation.Form R T} {χ : sites.D v →* R}
  {E : Embedding (Δ.action.comp (sites.loc v)) M} {P : W.Points E}

/-- Use the diagonal presentation constructed from point data.
The supplied decomposition can be P.decomposition, computed once
from finiteness modulo the isogeny and completeness. -/
def geometric (fixed : ∀ g, ν (sites.loc v g) = 1)
    (C : P.Decomposition) (s : Data W f χ)
    (B₀ : Level π m L ((specialized a ν 1).comp (sites.loc v)))
    (hm : 0 < m) (kill₀ : B₀.ρ (π ^ m) = 0)
    (identify : ∀ t, W.t m t = E.i (Δ.seq.i (B₀.p t))) (base : Q.base.pos v = C.positive B₀)
    (q : Level π 1 L (L₀.comp (sites.loc v))) (kill : q.ρ π = 0)
    (res : D.pos v = C.positive q)
    (square : ∀ t, p (embed G (B₀.p t)) = q.p t)
    {n : ℕ} (nil : RingHom.ker red.ρ ^ n = ⊥)
    (sc : ∀ r, red.ρ (scalar G (B₀.ρ r)) = q.ρ r)
    (pair : ∀ x y, scalar G (B₀.ρ (f.pair x y)) = f'.pair (embed G (B₀.p x)) (embed G (B₀.p y)))
    (char : ∀ g, scalar G (B₀.ρ (χ g)) = χ' (sites.loc v g)) :
    Place Q D red Δ v (Fintype.card C.U) where
  condition := P.infinite
  check := by
    rw [base]
    exact Or.inl (C.certified B₀ (Δ.seq.restrict (sites.loc v)) identify)
  divisible := P.divisible B₀ (Δ.seq.restrict (sites.loc v)) identify hm
  silent h := (h fixed).elim
  chart := s.fixedChart Q v fixed C.lifts C.minimal C.source C.target
    (W.mem_integral P.digits P.compat) B₀ kill₀ base D q kill res square red nil sc pair char
  rank := by
    unfold positiveAt
    rw [res,C.fixedRank q kill,C.positiveRank q kill,add_comm]

end Geometric

variable {Q D red Δ} {e : A → ℕ} (C : ∀ v, Place Q D red Δ v (e v))

def baseline : Baseline Q Δ where
  retained v _ := (C v).condition
  check v _ := (C v).check
  silent v := (C v).silent

def charts : Chart.Family p (RingHom.ker red.ρ) f' χ' f₀ χ₀ Q.source D :=
  fun v => (C v).chart

include C in
theorem dims (euler : ∀ w, Module.finrank k (HAt sites L₀ O w) =
    2 * (Module.finrank k (LinearMap.ker (FibreSubgroup.principal (L₀.comp (sites.loc w)))) + e w)) :
    ∀ w, Module.finrank k (HAt sites L₀ O w) ≤ 2 * Module.finrank k (positiveAt D w) :=
  fun w => (euler w).le.trans (Nat.mul_le_mul_left _ (C w).rank)

end Place
end Selmer.WeilLocal

#print axioms Selmer.WeilLocal.Place.zero
#print axioms Selmer.WeilLocal.Place.geometric
#print axioms Selmer.WeilLocal.Place.baseline
#print axioms Selmer.WeilLocal.Place.charts
#print axioms Selmer.WeilLocal.Place.dims
