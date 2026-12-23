import MRChecks.Digits
import MRChecks.Precision

/-!
# From the punctured polynomial to an actual higher-level correction

Local tests act on integral cochains. The transfer uses two lattice
maps whose composites are powers of the uniformizer. It loses exactly
the depth of the change of lattice in both the approximation and the
precision at which the conditions are satisfied.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Lifted
open Finset MRChecks.Action MRChecks.Power MRChecks.Expansion MRChecks.Digits
open MRChecks.Cochains MRChecks.Interpolation MRChecks.Precision

variable {ι R S G M T : Type} [DecidableEq ι] [CommRing R] [CommRing S]
    [Group G] [AddCommGroup M] [Module S M] [DistribMulAction G M]
    [AddCommGroup T] [DistribMulAction G T]
    {π : R} {z : ι} {J : Finset ι} (A : Box π z J G S M T)

def evaluation (g : G) := eval π (A.raw g) (insert z J)
def differential (f : G → A.U) (g h : G) :=
  factor π (A.a g) (insert z J) (z::J.toList) • A.base g (f h) - f (g*h) + f g
def Global (n : ℕ) (f : G → A.U) :=
  ∀ g h, differential A f g h ∈ multiples π n A.U

theorem first : Global A (#J) (evaluation A) := by
  intro g h
  let D := Defect.err π (A.a g) (z::J.toList) (row A g h) (A.raw (g*h)) (A.raw g)
  let L := multiples π (#J) A.U
  have step : eval π D (insert z J) - π^(#(insert z J)) • D (insert z J) ∈ L := by
    apply Interpolation.proper
    intro I hi
    unfold D
    rw [Defect.pointwise]
    exact weaken π (by omega : #J ≤ #J+2) (Expansion.on_face A g h I hi)
  have last : π^#(insert z J) • D (insert z J) ∈ L := by
    rw [card_insert_of_notMem A.out,pow_succ,mul_smul]
    exact ⟨_,rfl⟩
  have ok := L.add_mem step last
  rw [sub_add_cancel] at ok
  unfold D at ok
  rw [Defect.pointwise] at ok
  unfold row at ok
  rw [apply_map] at ok
  exact ok

theorem top_cocycle {f : G → A.U} (h : Global A (#J+2) f) : Crossed (upper A f) := by
  intro g k
  have eq := A.kills _ (h g k)
  rw [differential,map_add,map_sub,← A.upper_action,sub_add_eq_add_sub,sub_eq_zero] at eq
  exact eq.symm.trans (add_comm _ _)

def coeff (H : Finset ι) : G → A.U := fun g => A.raw g H

theorem cl (f : G → A.U) (l : ℕ) (g h : G) :
    differential A (π^l • f) g h = π^l • differential A f g h := by
  simp only [differential,Pi.smul_apply,map_smul,smul_add,smul_sub]
  rw [smul_comm _ (π^l)]

theorem cancel_global {l n : ℕ} {f : G → A.U}
    (h : Global A (l+n) (π^l • f)) : Global A n f := by
  intro g k
  obtain ⟨w,hw⟩ := h g k
  rw [cl,pow_add,mul_smul] at hw
  exact ⟨w,A.regular l hw⟩

variable {Place : Type} {P : Place → Type} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]

structure Tests (P : Place → Type) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] where
  restrict : ∀ i, (G → A.U) →ₗ[R] P i
  condition : ∀ i, Submodule R (P i)
  sat : ∀ i, Faces.Sat π (condition i)

variable (L : Tests A P)

def Local (n : ℕ) (f : G → A.U) :=
  ∀ i, L.restrict i f ∈ L.condition i ⊔ multiples π n (P i)

def polynomial (i : Place) (H : Finset ι) := L.restrict i (coeff A H)

theorem specialize (i : Place) :
    L.restrict i (evaluation A) = eval π (polynomial A L i) (insert z J) := by
  have rep : evaluation A = eval π (coeff A) (insert z J) := by
    funext g
    simp [evaluation,eval,Finset.sum_apply,coeff]
  rw [rep]
  simp only [eval,map_sum,map_smul,polynomial]

theorem zero (i : Place) : polynomial A L i (insert z J) = 0 := by
  have eq : coeff A (insert z J) = 0 := funext A.missing
  rw [polynomial,eq,map_zero]

theorem cancel_local {l n : ℕ} {f : G → A.U}
    (h : Local A L (l+n) (π^l • f)) : Local A L n f := by
  intro i
  have hv := h i
  rw [map_smul] at hv
  exact Power.near π _ (L.sat i) hv

/-- Use the original lattice for W, with up the scaled inclusion of the
working lattice and back the map in the other direction. The finite
groups Mid, Low, High are allowed to be groups of cocycles. The kernel
hypothesis then includes the elementary lifting of coboundaries. -/
structure Ladder where
  W : Type
  [aw : AddCommGroup W]
  [mw : Module R W]
  up : A.U →ₗ[R] W
  back : W →ₗ[R] A.U
  l : ℕ
  b : ℕ
  N : ℕ
  ub : l+b+2 ≤ #J
  enough : l+(#J+2) ≤ N
  back_up : ∀ x, back (up x) = π^l • x
  up_back : ∀ x, up (back x) = π^l • x
  I : Type
  C : Type
  [ac : AddCommGroup C]
  [mc : Module R C]
  div : Function.Surjective (fun x : C => π • x)
  lengths : I → Option ℕ
  gap : Gap lengths b N
  Low : Type
  Mid : Type
  High : Type
  [al : AddCommGroup Low]
  [am : AddCommGroup Mid]
  [ah : AddCommGroup High]
  low : Low →+ I → C
  mid : Mid →+ I → C
  high : High →+ I → C
  forget : Mid →+ Low
  reduce : High →+ Low
  imageM : ∀ a, AtLevel π lengths (#J) (mid a)
  ontoH : ∀ y, AtLevel π lengths N y → ∃ a, high a = y
  cmpM : ∀ a, low (forget a) = π^b • mid a
  cmpH : ∀ a, low (reduce a) = π^(N-(#J-b)) • high a
  kernel : ∀ c, low c = 0 → ∃ d, reduce d = c
  middle : Mid → G → W
  last : High → G → W
  enter : Global A (#J) (evaluation A) → Local A L (#J) (evaluation A) →
    ∃ a, middle a = up ∘ evaluation A
  congruence : ∀ a d, reduce d = forget a →
    ∀ g, last d g - middle a g ∈ multiples π (#J-b) W
  cocycle : ∀ d, Global A N (back ∘ last d)
  finite : ∀ d, Local A L N (back ∘ last d)

attribute [instance] Ladder.aw Ladder.mw Ladder.ac Ladder.mc Ladder.al Ladder.am Ladder.ah

variable (B : Ladder A L)

def FromHigh (f : G → A.U) := ∃ d, B.up ∘ f = B.last d

theorem precision {f : G → A.U} (h : FromHigh A L B f) :
    Global A (#J+2) f ∧ Local A L (#J+2) f := by
  obtain ⟨d,hd⟩ := h
  have he : B.back ∘ B.last d = π^B.l • f := by
    rw [← hd]
    exact funext (fun _ => B.back_up _)
  have hc := B.cocycle d
  have hl := B.finite d
  rw [he] at hc hl
  apply And.intro
  · apply cancel_global A (l := B.l)
    exact fun g k => weaken π B.enough (hc g k)
  · apply cancel_local A L (l := B.l)
    exact fun i => (sup_le_sup_left (weaken π B.enough) (L.condition i)) (hl i)

theorem correct (hi : Local A L (#J) (evaluation A)) :
    ∃ f, FromHigh A L B f ∧ Digits.near A f := by
  obtain ⟨a,ha⟩ := B.enter (first A) hi
  have hb := B.ub
  have hn := B.enough
  obtain ⟨d,hd⟩ := exact_lift π B.div B.gap (by omega : B.b ≤ #J) (by omega)
    B.low B.mid B.high B.forget B.reduce B.imageM B.ontoH B.cmpM B.cmpH B.kernel a
  have compare := B.congruence a d hd
  rw [ha] at compare
  have close (g : G) : ∃ w, B.last d g - B.up (evaluation A g) = π^(B.l+2) • w :=
    weaken π (by omega : B.l+2 ≤ #J-B.b) (compare g)
  choose w eq using close
  let f := fun g => evaluation A g + π^2 • B.back (w g)
  refine ⟨f,⟨d,?_⟩,?_⟩
  · funext g
    simp only [f,Function.comp_apply,map_add,map_smul,B.up_back,← mul_smul,← pow_add]
    rw [Nat.add_comm 2 B.l,← eq,add_sub_cancel]
  · intro g
    exact ⟨B.back (w g),add_sub_cancel_left _ _⟩

theorem choose_local {f : G → A.U} (h : FromHigh A L B f) (i : Place) :
    ∃ x ∈ L.condition i, L.restrict i f - x ∈ multiples π (#J+2) (P i) := by
  obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp ((precision A L B h).2 i)
  exact ⟨x,hx,by rw [← e,add_sub_cancel_left]; exact hy⟩

theorem corrected {f : G → A.U} (h : FromHigh A L B f) : Crossed (upper A f) :=
  top_cocycle A (precision A L B h).1

theorem close_at {f : G → A.U} (inside : Digits.near A f) (i : Place)
    {u : P i} (e : L.restrict i f - u ∈ multiples π (#J+2) (P i)) :
    ∃ v, u - eval π (polynomial A L i) (insert z J) = π^2 • v := by
  choose w eq using inside
  have eq' : f - evaluation A = π^2 • w := funext eq
  have h : L.restrict i f - L.restrict i (evaluation A) ∈ multiples π 2 (P i) := by
    rw [← map_sub,eq',map_smul]
    exact ⟨_,rfl⟩
  rw [specialize] at h
  have b := (multiples π 2 (P i)).sub_mem h (weaken π (by omega : 2 ≤ #J+2) e)
  rw [sub_sub_sub_cancel_left] at b
  exact b

end MRChecks.Lifted
#print axioms MRChecks.Lifted.correct
#print axioms MRChecks.Lifted.close_at
#print axioms MRChecks.Lifted.first
#print axioms MRChecks.Lifted.specialize
