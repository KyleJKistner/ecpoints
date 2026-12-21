import HalfLocal
import ArithmeticTables

/-!
# Reduced verification with raw cocycles at the actual sites

At each place only (dim H¹ / 2)² scalar entries are supplied. The rows
come from positive cocycles. No basis proof or tests on pairs of columns
are inputs. The two global tables are unchanged.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7000
noncomputable section
namespace Selmer.ArithDual.Audit
open Filter Primitive Boundary Bar ResidualRows ContinuousFibre
  ScalarRealization ScalarRealization.Compact Subcomplex ContinuousTail Module
section
variable {k W Γ : Type*} [Field k] [StarRing k] [TrivialStar k]
  [AddCommGroup W] [Module k W] [Group Γ] {N : Γ → Filter Γ}
  {L : Γ →* Module.End k W} {χ : Γ →* k} {f : Translation.Form k W}
  (act : LC₁ N L) (H : Conditions χ N)
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
  (I : H.H2 →ₗ[k] k) (P : Positive L N)

def RawCross : Prop :=
  ∃ (m : ℕ) (x y : Fin m → placeCycles L N),
    (∀ i, (x i).val ∈ P.u1) ∧
    (∀ i j, I (H.cls (localCycle act sim (x i) (y j))) = if i = j then 1 else 0) ∧
    finrank k (PlaceH1 L N) = 2*m

omit [TrivialStar k] in theorem empty (d : finrank k (PlaceH1 L N) = 0) : RawCross act H sim I P :=
  ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,d⟩

variable [FiniteDimensional k (PlaceH1 L N)]

theorem raw_iff (hi : Function.Injective I) (good : P.Good f χ)
    (d : finrank k (PlaceH1 L N) ≤ 2*finrank k (Pos P)) :
    LocalTable sim act H I ↔ RawCross act H sim I P := by
  rw [← local_iff sim act H I hi]
  constructor
  · intro h
    let b := finBasis k (Pos P)
    obtain ⟨y,hy⟩ := (cross_iff act H sim I P hi good d b).mp h
    have rep (i : Fin (finrank k (Pos P))) :
        ∃ x : placeCycles L N, x.val ∈ P.u1 ∧
          (placeBoundaries L N).mkQ x = (b i).val := (b i).property
    choose x hx ex using rep
    refine ⟨_,x,y,hx,?_,exact_size act H sim I P hi good d h⟩
    intro i j
    have e := hy i j
    rw [← ex,localCup_apply] at e
    exact e
  · rintro ⟨m,x,y,hx,hp,de⟩
    let B := post I (localCup act H sim)
    let r := fun i => (placeBoundaries L N).mkQ (x i)
    let t := fun i => (placeBoundaries L N).mkQ (y i)
    have hr (i) : r i ∈ Pos P := ⟨x i,hx i,rfl⟩
    have zero (i j) : B (r i) (r j) = 0 := by
      change I (localCup act H sim (r i) (r j)) = 0
      rw [positive_zero act H sim P good _ (hr i) _ (hr j),map_zero]
    have rev (i j) : B (t i) (r j) = if i = j then 1 else 0 := by
      change I (localCup act H sim (t i) (r j)) = _
      rw [local_symm]
      change I (H.cls (localCycle act sim (x j) (y i))) = _
      simp only [hp,eq_comm (a := j) (b := i)]
    have hinj := hyperbolic B r t zero hp rev de.le
    intro u v e
    apply hinj
    exact LinearMap.ext fun z => congrArg I (LinearMap.congr_fun e z)

end
universe u
variable {k W : Type u} {Γ S : Type*} [Field k] [Group Γ] [Fintype S]
  [AddCommGroup W] [Module k W] {N : Γ → Filter Γ} {A : Sites Γ S}
  {O : ∀ v, A.D v → Filter (A.D v)} {L : Γ →* Module.End k W}
  {χ : Γ →* k} (G : Diagram A L N O)
  [StarRing k] [TrivialStar k] {f : Translation.Form k W}
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
  (H : Conditions χ N) (K : ∀ v, Conditions (χ.comp (A.loc v)) (O v))
  (I : ∀ v, (K v).H2 →ₗ[k] k)
  (recip : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) a) = 0)

def Reduced : Prop :=
  (∀ v, RawCross (f := f) (χ := χ.comp (A.loc v))
    (G.action v) (K v) (fun g => sim (A.loc v g)) (I v) (G.pos v)) ∧
  ImageTable G sim (Data.ofLocal A H K G.loc I recip).base_descends ∧
  DefectTable G sim (Data.ofLocal A H K G.loc I recip).base_descends

theorem reduce_iff [∀ v, FiniteDimensional k (HAt A L O v)]
    (hi : ∀ v, Function.Injective (I v))
    (good : ∀ v, (G.pos v).Good f (χ.comp (A.loc v)))
    (d : ∀ v, finrank k (HAt A L O v) ≤ 2*finrank k (positiveAt G v)) :
    Reduced G sim H K I recip ↔ Tables G sim H K I recip := by
  unfold Reduced Tables
  refine and_congr_left' ?_
  exact forall_congr' fun v => (raw_iff (G.action v) (K v)
    (χ := χ.comp (A.loc v)) (f := f) (fun g => sim (A.loc v g))
    (I v) (G.pos v) (hi v) (good v) (d v)).symm

end Selmer.ArithDual.Audit
#print axioms Selmer.ArithDual.Audit.raw_iff
#print axioms Selmer.ArithDual.Audit.reduce_iff
