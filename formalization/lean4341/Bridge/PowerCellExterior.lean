import Bridge.PowerCellRecord

/-!
# Recovering the whole character from fixed exterior data and a reduced sample
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7100

namespace ECPoints.Exclusion.Pair
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame Filter Topology
open ECPoints.PowerLocal.Box
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {I : Type}
  {S : PrimeSet} {X Y : ℝ} {p : Nat.Primes} {n : ℕ}
  (code : ℕ → Nat.Primes → G → I)


abbrev Exterior (G : Type) [CommGroup G] [Fintype G] (p : Nat.Primes) (n : ℕ) (T : PrimeSet) :=
  Choices p n G × Split.BadChoices G {p} T

variable (T : PrimeSet)

def inside (X : ℝ) (b : Exterior G p n T) :=
  Sample G ({p} ∪ T) (X / (cost b.1 : ℝ) / Split.cost b.2)

def parts (G : Type) [CommGroup G] [Fintype G] (p : Nat.Primes) (n : ℕ) (X : ℝ) :
    Coordinates p n G X ≃ Sigma (inside (G:=G) (p:=p) (n:=n) T X) where
  toFun a := ⟨(a.1,Split.record T a.2),reduced T a⟩
  invFun r := ⟨r.1.1,Split.restore (X:=X / (cost r.1.1 : ℝ)) r.1.2 r.2⟩
  left_inv a := reinsert_self T a
  right_inv := by
    rintro ⟨⟨w,b⟩,y⟩
    have e := (Split.equiv G {p} T (X / (cost w : ℝ))).apply_symm_apply ⟨b,y⟩
    exact congrArg (fun r => (⟨(w,r.1),r.2⟩ :
      Sigma (inside (G:=G) (p:=p) (n:=n) T X))) e

private theorem fiber {B : Type} {A : B → Type} {J : Type} (f : ∀ b, A b → J)
    (a b : Sigma A) (h : (b.1, f b.1 b.2) = (a.1,f a.1 a.2)) :
    ∃ z : A a.1, f a.1 z = f a.1 a.2 ∧ Sigma.mk a.1 z = b := by
  rcases a with ⟨x,u⟩
  rcases b with ⟨y,v⟩
  obtain ⟨rfl,he⟩ := Prod.mk.inj h
  exact ⟨v,he,rfl⟩

def key (a : Coordinates p n G X) :=
  ((a.1,Split.record T a.2),recordData code X (reduced T a))

theorem key_iff (a b : Coordinates p n G X) (hn : noCollision X (reduced T a)) :
    key code T b = key code T a ↔
      ∃ y : Sample G ({p} ∪ T) (adjusted T a),
        matched X (reduced T a) (label code X (reduced T a)) y ∧ reinsert T a y = b := by
  let e := parts T G p n X
  let f := fun u (x : inside (G:=G) (p:=p) (n:=n) T X u) => recordData code X x
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := fiber f (e a) (e b) h
    refine ⟨y,(recordData_iff code X (reduced T a) _ hn).mp hy,?_⟩
    exact (congrArg e.symm he).trans (e.symm_apply_apply b)
  · rintro ⟨y,hy,rfl⟩
    have he := e.apply_symm_apply ⟨(e a).1,y⟩
    have eq := (recordData_iff code X (reduced T a) y hn).mpr hy
    exact (congrArg (fun r => (r.1,f r.1 r.2)) he).trans (congrArg (Prod.mk (e a).1) eq)

end ECPoints.Exclusion.Pair
#print axioms ECPoints.Exclusion.Pair.parts
#print axioms ECPoints.Exclusion.Pair.key_iff
