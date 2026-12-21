import Bridge.NorthPairs
import Bridge.PrimeSupport
import Selmer.FrameCharacter

/-!
# Baseline and switch characters on the restricted rational Galois group

Use the first markings in the baseline, and the difference of each
pair as one switch. All specializations agree with the baseline on
every old local group. The inverse switch map uses the convention of
the signed geometric frame. No condition on the old character is
needed beyond local constancy on the old restricted Galois group.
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

open Selmer.SwitchRing.Frame.Arithmetic
namespace Pairs
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
  {t : Set Nat.Primes} {ι : Type} (B : Pairs E p t ι)
  (χ : Additive (GKS (supQ t)) →+ Fin p.val)
  (hc : LC₁ (𝓝) (fun g => χ (ofMul g)))
local notation "R" => GKS (supQ B.support)
local notation "F" => Fin p.val

def left (i : ι) : Additive (R) →+ F := (B.first i).restrict (B.first_mem i)

def right (i : ι) : Additive (R) →+ F := (B.second i).restrict (B.second_mem i)

def delta (i : ι) : Additive (R) →+ F := B.right i - B.left i

lemma left_lc (i : ι) : LC₁ (𝓝) (fun g => B.left i (ofMul g)) :=
  (B.first i).restrict_lc _

lemma right_lc (i : ι) : LC₁ (𝓝) (fun g => B.right i (ofMul g)) :=
  (B.second i).restrict_lc _

lemma delta_lc (i : ι) : LC₁ (𝓝) (fun g => B.delta i (ofMul g)) := by
  intro g
  filter_upwards [B.left_lc i g,B.right_lc i g] with x hx hy using
    congrArg₂ (· - ·) hy hx

variable {v : Nat.Primes}

lemma left_loc (i : ι) (j : North.GLoc v) :
    B.left i (ofMul (Prime.loc point B.support v j)) =
      (B.first i).character (ofMul (North.loc v j)) :=
  (B.first i).restrict_loc _ _ _

lemma right_loc (i : ι) (j : North.GLoc v) :
    B.right i (ofMul (Prime.loc point B.support v j)) =
      (B.second i).character (ofMul (North.loc v j)) :=
  (B.second i).restrict_loc _ _ _

lemma delta_loc (i : ι) (hv : v ∈ t) (j : North.GLoc v) :
    B.delta i (ofMul (Prime.loc point B.support v j)) = 0 := by
  rw [delta,AddMonoidHom.sub_apply,right_loc,left_loc,B.matched i v hv j,sub_self]

lemma unchanged_loc (hv : v ∈ t) (j : North.GLoc v) :
    ν B.delta (Prime.loc point B.support v j) = 1 :=
  (unchanged _ _).mpr (fun i => B.delta_loc i hv j)

lemma changed_selected (w : B.support)
    (changed : ¬ ∀ j, ν B.delta (Prime.loc point B.support w.val j) = 1) :
    w.val ∈ B.selected :=
  (B.partition w).mpr (fun hw => changed (B.unchanged_loc hw))

lemma changed_quiet (w : B.support)
    (changed : ¬ ∀ j, ν B.delta (Prime.loc point B.support w.val j) = 1) :
    Quiet E p w.val :=
  B.selected_quiet _ (B.changed_selected w changed)

variable [Fintype ι]

lemma switches_lc : LC₁ (𝓝) (ν B.delta) := by
  intro g
  have h : ∀ᶠ x in 𝓝 g, ∀ i, B.delta i (ofMul x) = B.delta i (ofMul g) :=
    eventually_all.mpr (fun i => B.delta_lc i g)
  filter_upwards [h] with x hx
  apply Multiplicative.toAdd.injective
  exact funext (fun i => congrArg Neg.neg (hx i))

def base : Additive (R) →+ F where
  toFun g := χ (ofMul (Prime.project B.subset g.toMul)) + ∑ i, B.left i g
  map_zero' := by simp
  map_add' x y := by
    simp only [toMul_add,map_mul,ofMul_mul,map_add,Finset.sum_add_distrib]
    abel

lemma base_apply (g : R) :
    B.base χ (ofMul g) = χ (ofMul (Prime.project B.subset g)) +
      ∑ i, B.left i (ofMul g) := rfl

include hc in
theorem base_lc : LC₁ (𝓝) (fun g => B.base χ (ofMul g)) := by
  intro g
  have h : ∀ᶠ x in 𝓝 g, ∀ i, B.left i (ofMul x) = B.left i (ofMul g) :=
    eventually_all.mpr (fun i => B.left_lc i g)
  have ho : ∀ᶠ x in 𝓝 g, χ (ofMul (Prime.project B.subset x)) =
      χ (ofMul (Prime.project B.subset g)) :=
    ((projection_quotient (includePlaces B.subset)).continuous.tendsto g).eventually (hc _)
  filter_upwards [h,ho] with x hx he
  rw [base_apply,base_apply,he]
  exact congrArg (_ + ·) (Finset.sum_congr rfl (fun i _ => hx i))

variable (e : ι → Fin p.val)
local notation "ψ" => total (B.base χ) B.delta e

include hc in
theorem total_lc : LC₁ (𝓝) (fun g => (ψ) (ofMul g)) := by
  intro g
  have h : ∀ᶠ x in 𝓝 g, ∀ i, B.delta i (ofMul x) = B.delta i (ofMul g) :=
    eventually_all.mpr (fun i => B.delta_lc i g)
  filter_upwards [h,B.base_lc χ hc g] with x hx he
  rw [total_apply,total_apply,he]
  exact congrArg (_ + ·) (Finset.sum_congr rfl (fun i _ => congrArg (e i * ·) (hx i)))

theorem total_loc (hv : v ∈ t) (j : North.GLoc v) :
    (ψ) (ofMul (Prime.loc point B.support v j)) =
      B.base χ (ofMul (Prime.loc point B.support v j)) := by
  rw [total_apply]
  simp only [B.delta_loc _ hv,mul_zero,Finset.sum_const_zero,add_zero]

theorem old_loc (old : ∀ i, (B.first i).Vanishes t)
    (hv : v ∈ t) (j : North.GLoc v) :
    (ψ) (ofMul (Prime.loc point B.support v j)) =
      χ (ofMul (Prime.loc point t v j)) := by
  rw [total_loc B χ e hv,base_apply]
  have h : ∀ i, B.left i (ofMul (Prime.loc point B.support v j)) = 0 :=
    fun i => (B.left_loc i j).trans (old i v hv j)
  rw [Finset.sum_eq_zero (fun i _ => h i),add_zero]
  rfl


open scoped Fin.CommRing

theorem expansion (g : R) :
    (ψ) (ofMul g) = χ (ofMul (Prime.project B.subset g)) +
      ∑ i, ((1-e i) * B.left i (ofMul g) + e i * B.right i (ofMul g)) := by
  rw [total_apply,base_apply,add_assoc,← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro i _
  rw [delta,AddMonoidHom.sub_apply,mul_sub,sub_mul,one_mul]
  abel

theorem absolute_expansion (g : North.GQ) :
    (ψ) (ofMul (π B.support g)) = χ (ofMul (π t g)) +
      ∑ i, ((1-e i) * (B.first i).character (ofMul g) +
        e i * (B.second i).character (ofMul g)) := by
  rw [expansion]
  apply congrArg (χ (ofMul (π t g)) + ·)
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [left,right,Mark.Data.restrict,Mark.Data.restrict,Mark.etaAt_π,Mark.etaAt_π]
  rfl

theorem local_expansion (v : Nat.Primes) (j : North.GLoc v) :
    (ψ) (ofMul (Prime.loc point B.support v j)) =
      χ (ofMul (Prime.loc point t v j)) +
      ∑ i, ((1-e i) * (B.first i).character (ofMul (North.loc v j)) +
        e i * (B.second i).character (ofMul (North.loc v j))) := by
  rw [← loc_square,← loc_square,absolute_expansion]

lemma old_inertia (hv : v ∉ t) {j : North.GLoc v} (hj : j ∈ North.inertia v) :
    χ (ofMul (Prime.loc point t v j)) = 0 := by
  rw [← loc_square,π_inertia _ hv j hj,ofMul_one,map_zero]

theorem first_inertia (i : ι) {j : North.GLoc (B.first i).q}
    (hj : j ∈ North.inertia (B.first i).q) :
    (ψ) (ofMul (Prime.loc point B.support (B.first i).q j)) =
      (1-e i) * (B.first i).character (ofMul (North.loc (B.first i).q j)) := by
  rw [local_expansion,old_inertia χ (B.first_out i) hj,zero_add,Finset.sum_eq_single i]
  · rw [(B.second i).char_other (B.apart i i) _ hj,mul_zero,add_zero]
  · intro l _ ne
    have h : (B.first i).q ≠ (B.first l).q := fun e => ne (B.first_inj e.symm)
    rw [(B.first l).char_other h _ hj,(B.second l).char_other (B.apart i l) _ hj,
      mul_zero,mul_zero,add_zero]
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem second_inertia (i : ι) {j : North.GLoc (B.second i).q}
    (hj : j ∈ North.inertia (B.second i).q) :
    (ψ) (ofMul (Prime.loc point B.support (B.second i).q j)) =
      e i * (B.second i).character (ofMul (North.loc (B.second i).q j)) := by
  rw [local_expansion,old_inertia χ (B.second_out i) hj,zero_add,Finset.sum_eq_single i]
  · rw [(B.first i).char_other (B.apart i i).symm _ hj,mul_zero,zero_add]
  · intro l _ ne
    have h : (B.second i).q ≠ (B.second l).q := fun e => ne (B.second_inj e.symm)
    rw [(B.first l).char_other (B.apart l i).symm _ hj,(B.second l).char_other h _ hj,
      mul_zero,mul_zero,add_zero]
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem other_inertia (hv : v ∉ B.selected) {j : North.GLoc v} (hj : j ∈ North.inertia v) :
    (ψ) (ofMul (Prime.loc point B.support v j)) = χ (ofMul (Prime.loc point t v j)) := by
  rw [local_expansion,Finset.sum_eq_zero,add_zero]
  intro i _
  have h : v ≠ (B.first i).q := fun e => hv (Or.inl ⟨i,e.symm⟩)
  have h' : v ≠ (B.second i).q := fun e => hv (Or.inr ⟨i,e.symm⟩)
  rw [(B.first i).char_other h _ hj,(B.second i).char_other h' _ hj,
    mul_zero,mul_zero,add_zero]

theorem first_tau (i : ι) :
    (ψ) (ofMul (Prime.loc point B.support (B.first i).q (North.tau _))) =
      (1-e i) * (B.first i).value := by
  rw [first_inertia B χ e i (North.tau_mem _),Mark.Data.char_tau,ite_eq_left rfl]

theorem second_tau (i : ι) :
    (ψ) (ofMul (Prime.loc point B.support (B.second i).q (North.tau _))) =
      e i * (B.second i).value := by
  rw [second_inertia B χ e i (North.tau_mem _),Mark.Data.char_tau,ite_eq_left rfl]


local instance finDomain (p : Nat.Primes) : IsDomain (Fin p.val) :=
  (ZMod.finEquiv p).injective.isDomain _

theorem first_ramifies (i : ι) :
    (∃ j ∈ North.inertia (B.first i).q,
      (ψ) (ofMul (Prime.loc point B.support (B.first i).q j)) ≠ 0) ↔ e i ≠ 1 := by
  constructor
  · rintro ⟨j,hj,h⟩ he
    apply h
    rw [first_inertia B χ e i hj,he,sub_self,zero_mul]
  · intro he
    refine ⟨North.tau _,North.tau_mem _,?_⟩
    rw [first_tau]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm he)) (B.first i).nonzero

theorem second_ramifies (i : ι) :
    (∃ j ∈ North.inertia (B.second i).q,
      (ψ) (ofMul (Prime.loc point B.support (B.second i).q j)) ≠ 0) ↔ e i ≠ 0 := by
  constructor
  · rintro ⟨j,hj,h⟩ he
    apply h
    rw [second_inertia B χ e i hj,he,zero_mul]
  · intro he
    refine ⟨North.tau _,North.tau_mem _,?_⟩
    rw [second_tau]
    exact mul_ne_zero he (B.second i).nonzero

theorem independent : Injective (total (B.base χ) B.delta) := by
  intro e f h
  funext i
  have eq := congrArg (fun c : Additive (R) →+ F =>
    c (ofMul (Prime.loc point B.support (B.second i).q (North.tau _)))) h
  rw [B.second_tau χ e i,B.second_tau χ f i] at eq
  exact mul_right_cancel₀ (B.second i).nonzero eq

omit [Fintype ι]

lemma delta_second (i : ι) :
    B.delta i (ofMul (Prime.loc point B.support (B.second i).q (North.tau _))) =
      (B.second i).value := by
  rw [delta,AddMonoidHom.sub_apply,right_loc,left_loc,Mark.Data.char_tau,
    Mark.Data.char_tau,ite_eq_left rfl,ite_eq_right (B.apart i i).symm,sub_zero]

lemma delta_first (i : ι) :
    B.delta i (ofMul (Prime.loc point B.support (B.first i).q (North.tau _))) =
      -(B.first i).value := by
  rw [delta,AddMonoidHom.sub_apply,right_loc,left_loc,Mark.Data.char_tau,
    Mark.Data.char_tau,ite_eq_right (B.apart i i),ite_eq_left rfl,zero_sub]

theorem changed_iff (w : B.support) :
    (¬ ∀ j, ν B.delta (Prime.loc point B.support w.val j) = 1) ↔ w.val ∈ B.selected := by
  refine ⟨B.changed_selected w,?_⟩
  rintro h same
  have zero (i : ι) := (unchanged _ _).mp (same (North.tau _)) i
  rcases h with ⟨i,hi⟩|⟨i,hi⟩
  · have e := zero i
    rw [← show (B.first i).q = w.val from hi,delta_first,neg_eq_zero] at e
    exact (B.first i).nonzero e
  · have e := zero i
    rw [← show (B.second i).q = w.val from hi,delta_second] at e
    exact (B.second i).nonzero e

end Pairs
end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.Pairs.base_lc
#print axioms ECPoints.Global.NorthBridge.Pairs.total_lc
#print axioms ECPoints.Global.NorthBridge.Pairs.old_loc
#print axioms ECPoints.Global.NorthBridge.Pairs.absolute_expansion
#print axioms ECPoints.Global.NorthBridge.Pairs.first_ramifies
#print axioms ECPoints.Global.NorthBridge.Pairs.second_ramifies
#print axioms ECPoints.Global.NorthBridge.Pairs.independent
#print axioms ECPoints.Global.NorthBridge.Pairs.changed_iff
