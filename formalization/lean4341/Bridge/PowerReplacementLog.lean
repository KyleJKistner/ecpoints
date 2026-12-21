import Bridge.PowerReplacementTail

/-!
# A concrete observable log for independent labels

The initial entries and the revealed positions list only their primes,
their inertia maps, and their assigned final Frobenius values. An
unrevealed position contributes nothing to the log. No Frobenius
evaluation of the seed occurs among these entries.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 110000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (d : ℕ)
local notation "M" => p.val ^ (d+1)
local notation "C" => Multiplicative (ZMod (M))
local notation "k" => ZMod p
variable (m : ℕ)
variable {Ω Γ : Type} [Fintype Ω]

/-- The inertia restriction and the assigned Frobenius value. -/
abbrev Datum (v : Nat.Primes) := (inertia v →* (C)) × (C)
abbrev Table := ∀ v : Nat.Primes, Option (Datum p d v)

namespace Assignment
variable {E p d} (A : Assignment E p d)

def entry (v : Nat.Primes) (hv : v ∈ A.kept) : Datum p d v :=
  ⟨(A.seed.comp (North.loc v)).comp (inertia v).subtype,A.label ⟨v,hv⟩⟩

def table (T : Set Nat.Primes) : Table p d :=
  fun v => if hv : v ∈ A.seen T then some (A.entry v (A.seen_kept T hv)) else none

theorem listed (T : Set Nat.Primes) (v : Nat.Primes) :
    A.table T v ≠ none ↔ v ∈ A.seen T := by
  unfold table
  split
  · next h => exact iff_of_true (Option.some_ne_none _) h
  · next h => exact iff_of_false (fun he => he rfl) h

variable (T : Set Nat.Primes) (D : Assignment E p d) (U : Set Nat.Primes)

theorem data_eq (h : A.table T = D.table U) (v : Nat.Primes)
    (hv : v ∈ A.seen T) (hu : v ∈ D.seen U) :
    A.entry v (A.seen_kept T hv) = D.entry v (D.seen_kept U hu) := by
  have he := congrFun h v
  rw [table,table,dite_eq_left hv,dite_eq_left hu] at he
  exact Option.some.inj he

theorem match_of_table (h : A.table T = D.table U) : A.Match T D U := by
  have e : A.seen T = D.seen U := by
    ext v
    rw [← A.listed,← D.listed,h]
  refine ⟨e,?_,?_⟩
  · intro v hv g hg
    have hu : v ∈ D.seen U := e ▸ hv
    have ha := congrArg (fun e : Datum p d v => e.1 ⟨g,hg⟩) (A.data_eq T D U h v hv hu)
    exact ha
  · intro v hv hu
    exact congrArg Prod.snd (A.data_eq T D U h v hv hu)

theorem table_of_match (h : A.Match T D U) : A.table T = D.table U := by
  funext v
  by_cases hv : v ∈ A.seen T
  · have hu : v ∈ D.seen U := h.sites ▸ hv
    rw [table,table,dite_eq_left hv,dite_eq_left hu]
    exact congrArg some (Prod.ext (MonoidHom.ext fun x => h.inertia_eq _ hv x.val x.property)
      (h.labels v hv hu))
  · have hu : v ∉ D.seen U := h.sites ▸ hv
    rw [table,table,dite_eq_right hv,dite_eq_right hu]

end Assignment

namespace Draw
variable {E p d m} (D : Draw E p d m)

/-- Exactly one entry, at the exposed location. -/
def slot (i : Fin m) : Table p d :=
  fun v => if e : v = D.place i then
    some (D.A.entry v (D.A.covers v (.inl (e.symm ▸ D.A.active_of_hit (D.effective i)))))
  else none

def record (i : ℕ) := D.A.table (D.future i)

theorem update (i : Fin m) (v : Nat.Primes) :
    D.record (i.val+1) v = (D.slot i v).or (D.record i.val v) := by
  by_cases he : v = D.place i
  · subst v
    have h : D.place i ∈ D.A.seen (D.future (i.val+1)) :=
      ⟨D.unmasked i,.inr (D.effective i)⟩
    rw [record,Assignment.table,dite_eq_left h,slot,dite_eq_left rfl]
    rfl
  · have hv : v ∈ D.A.seen (D.future i.val) ↔ v ∈ D.A.seen (D.future (i.val+1)) := by
      simp only [D.tail,Assignment.seen,Set.mem_ofPred_eq,Set.mem_insert_iff,he,false_or]
    rw [slot,dite_eq_right he]
    unfold record Assignment.table
    by_cases h : v ∈ D.A.seen (D.future i.val)
    · rw [dite_eq_left h,dite_eq_left (hv.mp h)]
      rfl
    · rw [dite_eq_right h,dite_eq_right (mt hv.mpr h)]
      rfl

/-- A deterministic list of revealed data. The function of j has
value none at every position that has not yet been exposed. -/
def log (i : ℕ) : Table p d × (Fin m → Option (Table p d)) :=
  (D.record 0,fun j => if j.val < i then some (D.slot j) else none)

variable {D} {D' : Draw E p d m}

theorem record_eq {i : ℕ} (hi : i ≤ m) (base : D.record 0 = D'.record 0)
    (prior : ∀ j : Fin m, j.val < i → D.slot j = D'.slot j) :
    D.record i = D'.record i := by
  induction i with
  | zero => exact base
  | succ i ih =>
    have h := ih (Nat.le_of_succ_le hi) (fun j hj => prior j (Nat.lt_succ_of_lt hj))
    let a : Fin m := ⟨i,hi⟩
    funext v
    change D.record (a.val+1) v = D'.record (a.val+1) v
    rw [D.update,D'.update,prior a (Nat.lt_succ_self i)]
    exact congrArg ((D'.slot a v).or ·) (congrFun h v)

theorem known {i : ℕ} (hi : i ≤ m) (e : D.log i = D'.log i) :
    D.A.Match (D.future i) D'.A (D'.future i) := by
  apply Assignment.match_of_table
  apply record_eq hi (congrArg Prod.fst e)
  intro j hj
  have h := congrFun (congrArg Prod.snd e) j
  simp only [log,ite_eq_left hj,Option.some.injEq] at h
  exact h

theorem log_prefix {i j : ℕ} (le : j ≤ i) (e : D.log i = D'.log i) : D.log j = D'.log j := by
  have base := congrArg Prod.fst e
  refine Prod.ext base ?_
  funext t
  have h := congrFun (congrArg Prod.snd e) t
  by_cases ht : t.val < j
  · have hi := lt_of_lt_of_le ht le
    simp only [log,ite_eq_left hi,ite_eq_left ht] at h ⊢
    exact h
  · simp only [log,ite_eq_right ht]

end Draw
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Assignment.table_of_match
#print axioms ECPoints.PowerLocal.Replacement.Draw.log_prefix
#print axioms ECPoints.PowerLocal.Replacement.Draw.update
#print axioms ECPoints.PowerLocal.Replacement.Draw.known
