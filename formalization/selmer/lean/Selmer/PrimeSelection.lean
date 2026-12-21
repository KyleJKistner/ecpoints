import Selmer.Marked
import Selmer.Increments
import Selmer.Relative

/-!
# Prime selection and histories

Unconditioned integer endpoint counts give a uniform statement for
the marked samples of any feasible type. Frobenius identification,
the endpoint estimates and the retained boxes are arithmetic inputs.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Marked
open Fintype Selection Selection.Model
open scoped Classical

universe uG uM uA uB

theorem prime_selection {m D Q : ℕ} (hm : 0 < m) (hD : 0 < D) (hQ : 0 < Q)
    (d c b₀ l : ℕ) {ε K : ℚ} (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀,
      ∀ {G : Type uG} {M : Type uM} {A : Type uA} {B : Type uB} {Y : Type} {p k : ℕ}
        [Fintype G] [Fintype M] [Fintype A] [Fintype B] [DecidableEq B]
        [Group G] [Group M] [NeZero p] [Fintype Y]
        (L : Model G M A B p k) (I : Interval) (H : ℚ) (g : Y → G) (live : Y → Prop)
        (a : Vec B p k) (W : A → Prop),
      card B ≤ T^2 + b₀ → card M ≤ D → p^k ≤ Q → Function.Surjective L.cl →
      Counts L g live I →
      Increments I H (Rates.scale m T) (Rates.loss d c T) →
      (∃ g, L.condition a W g) →
      K * Rates.loss l 0 T < (card (Cell L g a W) : ℚ) ∧
      (∀ f : A → ℚ, (∀ x, |f x| ≤ 1) →
        (T : ℚ)^2 * |Exposure.uniform (fun y : Cell L g a W => value L g live f y.val) -
          L.frac (uniform G) (uniform G) a W f| < ε) ∧
      (∀ E : A → Prop, (∃ g, L.condition a (fun x => W x ∧ E x) g) →
        1 / (2 * (D : ℚ)) < Exposure.uniform (fun y : Cell L g a W => value L g live (hit E) y.val)) := by
  obtain ⟨N,hN⟩ := selection_from_increments.{uG,uM,uA,uB} hm hD hQ d c b₀ l hε hK
  refine ⟨N, ?_⟩
  intro T hT G M A B Y p k _ _ _ _ _ _ _ _ _ L I H g live a W hb hdeg hq hcl data hs ha
  have hn := sub_pos.mpr I.grows
  obtain ⟨_,size,means,events⟩ := hN T hT L I H _ _ a W hb hdeg hq hcl
    (dominated hn g live) (to_raw L g live data live (fun _ h => h))
    (to_raw L g live data _ (fun _ _ => trivial)) hs ha
  rw [den_count, mul_div_cancel₀ _ hn.ne'] at size
  refine ⟨size, ?_, ?_⟩
  · intro f hf
    rw [← cell_mean L g live hn]
    exact means f hf
  · intro E he
    rw [← cell_mean L g live hn]
    exact events E he


section History
variable {G M A B Y : Type} {p k D : ℕ}
  [Fintype G] [Fintype M] [Fintype A] [Fintype B] [DecidableEq B]
  [Group G] [Group M] [NeZero p] [Fintype Y]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {X R : ι → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (R i)] [∀ i, Fintype (R i)]
  (v : ∀ i, X i → R i)

/-- On a fixed pretrial history, identify the marked cell by a bijection
and the acceptance test by a pointwise equivalence. No conditional
probability identity or lower bound on the empirical frequency is assumed. -/
theorem endpoint_of_history {S : Finset ι} {i : ι} (hi : i ∉ S) (r : ∀ j, R j)
    (H : Exposure.Outcome v → Prop) (fixed : ∀ z, H z → z.1 = r)
    (past : ∀ b, Exposure.Past S (fun x => H ⟨r,b,x⟩)) (success : X i → Prop)
    (L : Model G M A B p k) (I : Interval) (g : Y → G) (live : Y → Prop)
    (data : Counts L g live I) (a : Vec B p k) (W E : A → Prop)
    (degree : card M ≤ D) (possible : ∃ s, L.condition a (fun x => W x ∧ E x) s)
    (small : 3 * error A p k I ≤ 1 / ((D : ℚ) * ((p^k : ℕ)^card B : ℕ)))
    (e : Exposure.Cell v r i ≃ Cell L g a W)
    (match_event : ∀ t, success t.val ↔ live (e t).val ∧ E (L.cl (L.r (g (e t).val)))) :
    Relative.Endpoint D (∑ z, if H z then Exposure.weight v z else 0)
      (∑ z, if H z ∧ success (z.2.2 i).val then Exposure.weight v z else 0) := by

  have hn := sub_pos.mpr I.grows
  refine Relative.Endpoint.of_counts L (dominated hn g live)
    (to_raw L g live data live (fun _ h => h)) (to_raw L g live data _ (fun _ _ => trivial))
    a W E degree possible small ?_
  rw [Exposure.history_mass v hi r H fixed past success, cell_mean L g live hn,
    ← Exposure.uniform_equiv e]
  apply congrArg (fun x => _ * x)
  apply congrArg Exposure.uniform
  funext t
  rw [show success t.val = _ from propext (match_event t)]
  unfold value hit
  split_ifs <;> first | rfl | tauto

end History
end Selmer.Marked
#print axioms Selmer.Marked.prime_selection
#print axioms Selmer.Marked.endpoint_of_history

