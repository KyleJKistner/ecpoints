import MRField.Release.Selmer.RowsJet
import MRField.Release.Selmer.ProjectiveTablesSocle
import MRField.Release.Selmer.ResidualSplitting

/-!
# Low-degree reduction of actual cochains

Only the local summands require compatibility conditions. The maps on
unrestricted terms are entrywise reduction and commute with the fibre
differentials.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ResidualRows
open Primitive Filter Bar Boundary RawFibre Subcomplex ContinuousFibre

variable {E k V W Γ S : Type*} [CommRing E] [Field k]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module k W] [Group Γ]
  {L : Γ →* Module.End E V} {L₀ : Γ →* Module.End k W}
  {A : Sites Γ S} {N : Γ → Filter Γ} {M : ∀ v, A.D v → Filter (A.D v)}

structure LowTerms (p : V →+ W) (P : Positive L N) (Q : Positive L₀ N) : Prop where
  lift : ∀ x ∈ Q.u0, ∃ a ∈ P.u0, p a = x
  reduce : ∀ x ∈ P.u0, p x ∈ Q.u0
  one : ∀ a ∈ P.u1, (p ∘ a) ∈ Q.u1

def oneAdd (A : Sites Γ S) (p : V →+ W) : One A V →+ One A W where
  toFun := one A p
  map_zero' := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext g; exact map_zero p
    · funext v g; exact map_zero p
    · funext v; exact map_zero p
  map_add' z t := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext g; exact map_add p _ _
    · funext v g; exact map_add p _ _
    · funext v; exact map_add p _ _


variable (F : Diagram A L N M) (G : Diagram A L₀ N M)
  {p : V →+ W} (low : ∀ v, LowTerms p (F.pos v) (G.pos v))

include low in
theorem reduce_one (x : F.X) : oneAdd A p x.val ∈ G.X := by
  obtain ⟨hc,hp⟩ := (F.mem_X _).mp x.property
  exact (G.mem_X _).mpr ⟨fun g => (hc g).mono (fun _ e => congrArg p e),
    fun v => (low v).one _ (hp v)⟩

def bottomMap (p : V →+ W) (x : V × (S → V)) : W × (S → W) :=
  (p x.1,p ∘ x.2)

include low in
theorem reduce_bottom (x : F.B) : bottomMap p x.val ∈ G.B :=
  (G.mem_B _).mpr fun v => (low v).reduce _ ((F.mem_B _).mp x.property v)

include low in
theorem lift_bottom (surj : Function.Surjective p) (z : G.B) :
    ∃ x : F.B, bottomMap p x.val = z.val := by
  obtain ⟨u,hu⟩ := surj z.val.1
  choose t ht et using fun v => (low v).lift _ ((G.mem_B _).mp z.property v)
  exact ⟨⟨(u,t),(F.mem_B _).mpr ht⟩,Prod.ext hu (funext et)⟩

theorem bottom_map (A : Sites Γ S) (act : ∀ g x, p (L g x) = L₀ g (p x))
    (x : V × (S → V)) :
    oneAdd A p (BarSymmetry.bottom A L x.1 x.2) =
      BarSymmetry.bottom A L₀ (bottomMap p x).1 (bottomMap p x).2 := by
  change one A p _ = _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext g; simp only [one,BarSymmetry.bottom,d0,bottomMap,Function.comp_apply,map_sub,act]
  · funext v g
    simp only [one, BarSymmetry.bottom,d0,bottomMap,Function.comp_apply,MonoidHom.comp_apply,
      map_sub,act]
  · funext v; exact map_sub p _ _

section
variable [Finite E] {m : Ideal E} [m.IsMaximal] {n : ℕ}
  (hI : m ^ n = ⊥) (pos : ∀ v, (F.pos v).Terms)
  (ker : ∀ x, p x = 0 ↔ x ∈ m • (⊤ : Submodule E V))

include hI pos ker

theorem one_zero_iff (x : F.X) :
    oneAdd A p x.val = 0 ↔ x ∈ m • (⊤ : Submodule E F.X) := by
  rw [ProjectiveTables.x_pointwise hI pos]
  change one A p _ = _ ↔ _
  simp only [one,Prod.mk_eq_zero,funext_iff,Function.comp_apply,Pi.zero_apply,ker]


theorem two_zero_iff (x : F.Y) :
    two A p x.val = 0 ↔ x ∈ m • (⊤ : Submodule E F.Y) := by
  rw [ProjectiveTables.y_pointwise hI pos]
  simp only [two,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Prod.mk_eq_zero,funext_iff,
    Pi.zero_apply,ker]

theorem three_zero_iff (x : F.Z) :
    three A p x.val = 0 ↔ x ∈ m • (⊤ : Submodule E F.Z) := by
  rw [ProjectiveTables.z_pointwise hI pos]
  simp only [three,Prod.mk_eq_zero,funext_iff,Pi.zero_apply,ker]

/-- No nonzero fixed vector over the residue field implies injectivity
modulo m at the bottom of the integral fibre complex. -/
theorem no_invariants (act : ∀ g x, p (L g x) = L₀ g (p x))
    (no : ∀ w, (∀ g, L₀ g w = w) → w = 0) (z : F.B)
    (dz : F.differential₀ z ∈ m • (⊤ : Submodule E F.X)) :
    z ∈ m • (⊤ : Submodule E F.B) := by
  have h := (one_zero_iff F hI pos ker _).mpr dz
  rw [restrict₀_val] at h
  have eq := (bottom_map A act z.val).symm.trans h
  have hu : p z.val.1 = 0 :=
    no _ fun g => sub_eq_zero.mp (congrArg (fun x : One A W => x.1 g) eq)
  refine (ProjectiveTables.b_pointwise hI pos _).mpr ⟨(ker _).mp hu,fun v => (ker _).mp ?_⟩
  have e : p z.val.1 - p (z.val.2 v) = 0 :=
    congrArg (fun x : One A W => x.2.2 v) eq
  exact (sub_eq_zero.mp e).symm.trans hu

end


section
open DualNumber TrivSqZeroExt Frobenius
open scoped Selmer.Pairing
variable {R ι Λ : Type*} [CommRing R] [Algebra k R] [Group Λ]
  [StarRing R] [StarRing k] [Module R V]
  {f : Translation.Form R V} {c : Cochain f Λ ι}
  {π : Γ →* Λ} {f₀ : Translation.Form k W}
  (red : JetReduction c π f₀ L₀)
  (smul : ∀ a x, red.p (a • x) = red.ρ a • red.p x)
  {m : Ideal R[ε]} [m.IsMaximal] {n : ℕ}

include smul in
theorem JetReduction.jet_smul (a : R[ε]) (x : Jet.V R V) :
    red.jet (a • x) = red.aug a • red.jet x := smul a.fst (Jet.fst x)

include smul in
theorem JetReduction.jet_iff (hI : m ^ n = ⊥) (x : Jet.V R V) :
    red.jet x = 0 ↔ x ∈ m • (⊤ : Submodule R[ε] (Jet.V R V)) := by
  refine ⟨red.jet_kernel hI x,fun hx => ?_⟩
  refine Submodule.smul_induction_on (p := fun y => red.jet y = 0) hx ?_ ?_
  · intro a ha u _
    rw [red.maximal hI, RingHom.mem_ker] at ha
    rw [red.jet_smul smul,ha,zero_smul]
  · intro a b ha hb
    rw [map_add,ha,hb,add_zero]

end
end Selmer.ResidualRows

#print axioms Selmer.ResidualRows.no_invariants
#print axioms Selmer.ResidualRows.JetReduction.jet_iff

