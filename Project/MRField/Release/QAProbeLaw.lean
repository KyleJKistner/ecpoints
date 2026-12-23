import MRChecks.Expansion
import MRChecks.Fresh
import Mathlib.Algebra.Module.ZMod

/-! Recovering the inertia laws of the old polynomials directly from
Expansion.Box. Only the residual base action on the selected inertia
and the first digit of each switch are used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace QAProbe
open MRChecks MRChecks.Inertia MRChecks.Cochains MRChecks.Expansion
open Finset
open scoped Classical

variable {G ι : Type} [Group G] [DecidableEq ι] {p : ℕ}

/-- The scalar Tate-twist action is abelian, in any additive coordinates. -/
theorem scalar_fixes [DistribMulAction G (ZMod p)] (τ : ι → G) : fixes τ (ZMod p) := by
  have sm (g : G) (x : ZMod p) : g • x = x * (g • (1 : ZMod p)) := by
    let f : ZMod p →+ ZMod p := AddMonoidHom.mk' (fun a => g • a) (smul_add g)
    have e := (f.toZModLinearMap p).map_smul x 1
    rw [smul_eq_mul,mul_one,smul_eq_mul] at e
    exact e
  intro i g x
  let y := (g * τ i)⁻¹ • x
  have commute : τ i • (g • y) = g • (τ i • y) := by
    rw [sm (τ i) (g • y),sm g (τ i • y),sm g y,sm (τ i) y,mul_assoc,mul_assoc,mul_comm (g • (1 : ZMod p))]
  calc
    _ = comm (τ i) g • ((g * τ i) • y) := by rw [show (g * τ i) • y = x from smul_inv_smul _ _]
    _ = (τ i * g) • y := by rw [← mul_smul,comm_mul]
    _ = x := by rw [mul_smul,commute,← mul_smul]; exact smul_inv_smul _ _

namespace Box
open MRChecks.Action
variable {R V M T : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M]
    [AddCommGroup T] [DistribMulAction G T]
    {π : R} {z : ι} {J : Finset ι}

theorem single_act (a : ι → R) (l : List ι) (nd : l.Nodup) (i : ι) (b : ℤ)
    (h : ∀ k ∈ l, ∀ x : V, a k • x = if k = i then b • x else 0)
    (X : Finset ι → V) (H : Finset ι) :
    act 0 a l X H = X H + if i ∈ l ∧ i ∈ H then b • X (H.erase i) else 0 := by
  induction l generalizing H with
  | nil => simp [act]
  | cons k l ih =>
    have he := h k List.mem_cons_self
    obtain ⟨hk,hl⟩ := List.nodup_cons.mp nd
    specialize ih hl (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
    rw [act,adjust]
    by_cases eq : k = i
    · subst k
      by_cases hi : i ∈ H <;> simp [ih,he,hk,hi]
    by_cases hh : k ∈ H <;> simp [ih,he,eq,Ne.symm eq,hh]

theorem at_empty (a : ι → R) (l : List ι) (X : Finset ι → V) :
    act 0 a l X ∅ = X ∅ := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [act,adjust,ih]

variable (B : Expansion.Box π z J G (ZMod p) M T)

theorem scalar_mul (a : R) (b : ℤ) (he : B.scalar a = b) (x : B.V) :
    a • x = b • x := by
  let w := B.pack (fun _ => x)
  have eq : B.read ∅ w = x := B.coeff _ _ (empty_subset _)
  rw [← eq,← B.respects _ (empty_subset _),he,Int.cast_smul_eq_zsmul,map_zsmul]

theorem additive_at (g h : G) (k : ι) :
    B.scalar (B.a (g*h) k) = B.scalar (B.a g k) + B.scalar (B.a h k) := by
  simp [B.law,B.zero]

theorem switch_comm (g h : G) (k : ι) : B.scalar (B.a (comm g h) k) = 0 := by
  have e := additive_at B (comm g h) (h*g) k
  rw [comm_mul,additive_at,additive_at,add_comm (B.scalar (B.a h k))] at e
  exact add_right_cancel (e.symm.trans (zero_add _).symm)

variable (sur : Function.Surjective B.red)

include sur in
theorem packed (m : M) : ∃ v : Finset ι → B.U, B.pack (B.red ∘ v) = m := by
  choose v hv using fun H => sur (B.read H m)
  exact ⟨v,B.unique _ _ fun H hh => (B.coeff _ _ hh).trans (hv H)⟩

theorem empty_action (g : G) (v : Finset ι → B.U) :
    B.read ∅ (g • B.pack (B.red ∘ v)) = B.red (B.base g (v ∅)) :=
  (B.old_action g v ∅ (empty_subset _)).trans (at_empty _ _ _)

include sur in
theorem empty_congr (g : G) {x y : M} (h : B.read ∅ x = B.read ∅ y) :
    B.read ∅ (g • x) = B.read ∅ (g • y) := by
  obtain ⟨u,rfl⟩ := packed B sur x
  obtain ⟨v,rfl⟩ := packed B sur y
  rw [B.coeff _ _ (empty_subset _),B.coeff _ _ (empty_subset _)] at h
  have e : B.red ∘ (fun _ : Finset ι => u ∅) = B.red ∘ (fun _ => v ∅) := funext fun _ => h
  rw [empty_action,empty_action,← empty_action B g (fun _ => u ∅),
    ← empty_action B g (fun _ => v ∅),e]

include sur in
theorem base_comm (t : G) (ht : ∀ v, B.red (B.base t v) = B.red v) (g : G) (v : B.U) :
    B.red (B.base (comm t g) v) = B.red v := by
  have trivial (x : M) : B.read ∅ (t • x) = B.read ∅ x := by
    obtain ⟨u,rfl⟩ := packed B sur x
    rw [empty_action,ht,B.coeff _ _ (empty_subset _)]
    rfl
  let x := B.pack (B.red ∘ (fun _ => v))
  have he (y : M) : B.read ∅ (comm t g • ((g*t) • y)) = B.read ∅ ((g*t) • y) := by
    rw [← mul_smul,comm_mul,mul_smul,trivial,mul_smul]
    exact empty_congr B sur g (trivial y).symm
  have e := he ((g*t)⁻¹ • x)
  rw [smul_inv_smul] at e
  rw [← empty_action B (comm t g) (fun _ => v),e,B.coeff _ _ (empty_subset _)]
  rfl

include sur in
theorem one_shift (t : G) (ht : ∀ v, B.red (B.base t v) = B.red v)
    (i : ι) (b : ℤ) (ha : ∀ k ∈ J, B.scalar (B.a t k) = if k = i then (b : ZMod p) else 0)
    (x : M) {H : Finset ι} (hH : H ⊆ J) :
    B.read H (t • x - x) = if i ∈ H then b • B.read (H.erase i) x else 0 := by
  obtain ⟨v,rfl⟩ := packed B sur x
  have he (k) (hk : k ∈ J.toList) (y : B.V) :
      B.a t k • y = if k = i then b • y else 0 := by
    have e := ha k (mem_toList.mp hk)
    split
    · rename_i h
      exact scalar_mul B _ _ (by rwa [ite_eq_left h] at e) y
    rename_i h
    rw [ite_eq_right h] at e
    simpa using scalar_mul B (B.a t k) 0 (by simpa using e) y
  rw [map_sub,B.old_action _ _ _ hH,single_act _ _ J.nodup_toList i b he]
  rw [B.coeff _ _ hH,B.coeff _ _ ((erase_subset _ _).trans hH)]
  simp only [Function.comp_apply,ht,add_sub_cancel_left,mem_toList]
  by_cases hi : i ∈ H
  · simp [hi,hH hi]
  simp [hi]

include sur in
theorem comm_fixes (t : G) (ht : ∀ v, B.red (B.base t v) = B.red v) (g : G) (x : M) :
    comm t g • x = x := by
  apply sub_eq_zero.mp
  apply B.unique
  intro H hH
  rw [one_shift B sur _ (base_comm B sur t ht g) z 0 (by simp [switch_comm]) _ hH]
  simp

variable {D : Type} [AddCommGroup D] (φ : B.V →+ D)

/-- Restrict the coefficient table to the squarefree polynomial module.
Outside J the value must be zero for the full-function shift identity. -/
def coord (x : M) (H : Finset ι) : D := if H ⊆ J then φ (B.read H x) else 0

theorem coord_old (g : G) {H : Finset ι} (hH : H ⊆ J) :
    coord B φ (old B g) H = φ (B.red (B.raw g H)) := by
  rw [coord,ite_eq_left hH,Expansion.old,B.coeff _ _ hH]
  rfl

theorem coord_unique (inj : Function.Injective φ) (x y : M)
    (h : ∀ H ⊆ J, coord B φ x H = coord B φ y H) : x = y := by
  apply B.unique
  intro H hH
  apply inj
  simpa only [coord,ite_eq_left hH] using h H hH

include sur in
theorem law (τ : ι → G) (c : ι → ℤ)
    (base : ∀ i v, B.red (B.base (τ i) v) = B.red v)
    (digits : ∀ i, ∀ k ∈ J, B.scalar (B.a (τ i) k) = if k = i then (c i : ZMod p) else 0)
    (outside : ∀ i ∉ J, c i = 0) : Law τ (old B) c (coord B φ) := by
  refine ⟨Expansion.crossed B,fun i g => comm_fixes B sur _ (base i) g,?_⟩
  intro i x
  funext H
  by_cases hh : H ⊆ J
  · rw [coord,ite_eq_left hh,one_shift B sur _ (base i) _ _ (digits i) _ hh,
      TopShift.shift,coord,ite_eq_left ((erase_subset _ _).trans hh)]
    split <;> simp
  rw [coord,ite_eq_right hh,TopShift.shift]
  split
  · rename_i hi
    by_cases h : i ∈ J
    · have no : ¬ H.erase i ⊆ J := by
        intro he
        exact hh (by rw [← insert_erase hi]; exact insert_subset_iff.mpr ⟨h,he⟩)
      rw [coord,ite_eq_right no,smul_zero]
    rw [outside i h,zero_smul]
  rfl

end Box
end QAProbe
#print axioms QAProbe.scalar_fixes
#print axioms QAProbe.Box.single_act
#print axioms QAProbe.Box.scalar_mul
#print axioms QAProbe.Box.switch_comm
#print axioms QAProbe.Box.base_comm
#print axioms QAProbe.Box.one_shift
#print axioms QAProbe.Box.comm_fixes
#print axioms QAProbe.Box.coord_old
#print axioms QAProbe.Box.coord_unique
#print axioms QAProbe.Box.law
