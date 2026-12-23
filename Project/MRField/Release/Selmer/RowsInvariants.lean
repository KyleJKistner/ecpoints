import MRField.Release.Selmer.RowsLow

/-!
# Degree zero from a silent place

Besides the fixed-vector test over the residue field, there are two
direct criteria. A silent summand has no positive degree-zero term.
Alternatively, a lift of silent Frobenius in the global group kills
every degree-zero cocycle in the infinitesimal deformation.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ResidualRows
open Filter Bar Boundary RawFibre Subcomplex ContinuousFibre

variable {E V Γ S : Type*} [CommRing E] [AddCommGroup V] [Module E V] [Group Γ]
  {A : Sites Γ S} {L : Γ →* Module.End E V}
  {N : Γ → Filter Γ} {M : ∀ v, A.D v → Filter (A.D v)} (F : Diagram A L N M)
  {m : Ideal E} [m.IsMaximal] {n : ℕ}

theorem bottom_injective
    (fixed : ∀ u, (∀ g, L g u = u) → u = 0) :
    Function.Injective F.differential₀ := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have eq : BarSymmetry.bottom A L z.val.1 z.val.2 = 0 := congrArg Subtype.val hz
  have hu : z.val.1 = 0 :=
    fixed _ fun g => sub_eq_zero.mp (congrArg (fun x : One A V => x.1 g) eq)
  apply Subtype.ext
  refine Prod.ext hu (funext fun v => ?_)
  have e : z.val.1 - z.val.2 v = 0 := congrArg (fun x : One A V => x.2.2 v) eq
  exact (sub_eq_zero.mp e).symm.trans hu


theorem silent_summand [Module.Projective E F.B]
    (hI : m ^ n = ⊥) (v : S) (silent : (F.pos v).u0 = ⊥)
    (z : F.B) (dz : F.differential₀ z ∈ m • (⊤ : Submodule E F.X)) :
    z ∈ m • (⊤ : Submodule E F.B) := by
  refine (ProjectiveTables.injective_mem hI F.differential₀ ?_ z).mpr dz
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  have eq : BarSymmetry.bottom A L a.val.1 a.val.2 = 0 := congrArg Subtype.val ha
  have hv := (F.mem_B _).mp a.property v
  rw [silent,Submodule.mem_bot] at hv
  have diff (w : S) : a.val.1 = a.val.2 w :=
    sub_eq_zero.mp (congrArg (fun x : One A V => x.2.2 w) eq)
  have hu := (diff v).trans hv
  exact Subtype.ext (Prod.ext hu (funext fun w => (diff w).symm.trans hu))

open DualNumber Frobenius
open scoped Selmer.Pairing

variable {Λ ι : Type*} [Group Λ] [StarRing E]
  {f : Translation.Form E V} {c : Cochain f Λ ι} {dir : Direction Λ E}
  {π : Γ →* Λ} {I : Ideal E[ε]} [I.IsMaximal]

theorem silent_jet (D : Diagram A ((Jet.L c dir).comp π) N M)
    [Module.Projective E[ε] D.B] (hI : I ^ n = ⊥) (g : Γ) (silent : c.Silent (π g))
    (z : D.B) (dz : D.differential₀ z ∈ I • (⊤ : Submodule E[ε] D.X)) :
    z ∈ I • (⊤ : Submodule E[ε] D.B) := by
  refine (ProjectiveTables.injective_mem hI D.differential₀ (bottom_injective D ?_) z).mpr dz
  intro x hx
  have h : Jet.L c dir (π g) x = x := hx g
  have hf : c.L (π g) (Jet.fst x) = Jet.fst x := congrArg Jet.fst h
  have fixed (y : V) (e : c.L (π g) y = y) : y = 0 := by
    apply silent.2.1
    simp [e]
  have hz := fixed _ hf
  have hs := congrArg Jet.snd h
  rw [Jet.snd_L,hz,map_zero,smul_zero,sub_zero] at hs
  exact Jet.ext hz (fixed _ hs)

end Selmer.ResidualRows

#print axioms Selmer.ResidualRows.silent_summand
#print axioms Selmer.ResidualRows.silent_jet

