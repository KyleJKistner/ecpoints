import Bridge.PrimeHistoryPositive
import Selmer.OldContinuous

/-!
# Old global representatives without choices of local fillers

The commutative-ring version of ResidualRows.global_mem and lift_global
in Selmer.RowsGlobal. It applies before passing to residual classes.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace ECPoints.Global.Prime.Excision.History
open Selmer Boundary ContinuousFibre Primitive RawFibre Subcomplex
open Selmer.Bar Filter

variable {R W Γ S d : Type*} [CommRing R] [AddCommGroup W] [Module R W] [Group Γ]
  {L : Γ →* Module.End R W} {N : Γ → Filter Γ}
  {A : Sites Γ S} {M : ∀ v, A.D v → Filter (A.D v)}
  (G : Diagram A L N M)

def Satisfies (z : Γ → W) : Prop :=
  LC₁ N z ∧ d1 L z = 0 ∧ ∀ v, z ∘ A.loc v ∈ withPrincipal (L.comp (A.loc v)) (G.pos v).u1

theorem satisfied (x : OldContinuous.Columns G d) (i : d) :
    Satisfies G (fun g => x.global g i) := by
  refine ⟨x.lc_global i,congrArg (fun t : G.Y => t.val.1) (x.closed i),fun v => ?_⟩
  refine Submodule.mem_sup.mpr ⟨_, x.local_mem v i,_,⟨x.primitive v i,rfl⟩,?_⟩
  funext g
  exact (sub_eq_iff_eq_add'.mp (x.rel v g i)).symm

theorem fill {z : Γ → W} (hz : Satisfies G z) :
    ∃ y : G.X, G.differential₁ y = 0 ∧ y.val.1 = z := by
  obtain ⟨lc,dz,local₁⟩ := hz
  have lift (v : S) : ∃ b ∈ (G.pos v).u1, ∃ w,
      z ∘ A.loc v = b + d0 (L.comp (A.loc v)) w := by
    obtain ⟨b,hb,_,⟨w,rfl⟩,e⟩ := Submodule.mem_sup.mp (local₁ v)
    exact ⟨b,hb,w,e.symm⟩
  choose b hb w e using lift
  let y : G.X := ⟨(z,b,w),(G.mem_X _).mpr ⟨lc,hb⟩⟩
  refine ⟨y,Subtype.ext (Prod.ext dz (Prod.ext ?_ ?_)),rfl⟩
  · funext v
    change d1 (L.comp (A.loc v)) (b v) = 0
    have H := upper_diff A L y.val
    have H₀ : (diff A L y.val).2.2 v = 0 := sub_eq_zero.mpr (sub_eq_iff_eq_add'.mpr (e v))
    have H₁ := (closed A L H).2 v
    change d1 _ _ = (fun g h => d1 L z (A.loc v g) (A.loc v h)) -
      d1 (L.comp (A.loc v)) (b v) at H₁
    rw [H₀,dz] at H₁
    have zero : d1 (L.comp (A.loc v)) 0 = 0 := by funext g h; simp [d1]
    rw [zero] at H₁
    exact (sub_eq_zero.mp H₁.symm).symm
  · exact funext fun v => sub_eq_zero.mpr (sub_eq_iff_eq_add'.mpr (e v))

theorem columns_iff (a : Γ → d → W) :
    (∃ x : OldContinuous.Columns G d, x.global = a) ↔
      ∀ i, Satisfies G (fun g => a g i) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact satisfied G x
  intro h
  choose y hy ey using fun i => fill G (h i)
  exact ⟨⟨y,hy⟩,funext fun g => funext fun i => congrFun (ey i) g⟩

end ECPoints.Global.Prime.Excision.History
#print axioms ECPoints.Global.Prime.Excision.History.columns_iff
