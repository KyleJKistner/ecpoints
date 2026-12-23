import MRField.Release.QAInterpRatio
import MRField.Release.QACornerCore

/-! The punctured table for a constituent whose primitive representatives
may differ from the projections of the previously chosen full points. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace QAInterp
open MRField MRField.Orbit MRChecks.Power MRChecks.Interpolation MRChecks.Raw
open MRChecks.Action Finset SAV Filter
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {p m t l M d n : ℕ} [hp : Fact p.Prime]
    (F : Grid k p m t l M) (u v : Fin l → Fin M) (b : Bool)
    {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    (ρ : GK k →* Module.End (Coeff.O p t) V)
    (x : Finset (Fin l) → GK k → V) (c : V)
    (j : Fin l) (J : Finset (Fin l))
local notation "π" => Coeff.pi p t
local notation "σ" => actSign p t b
local notation "D" => insert j J
local notation "X" => shifted F u v σ ρ x c

structure Cut where
  out : j ∉ J
  reg : regular (Coeff.pi p t) V
  raw : GK k → Finset (Fin l) → V
  missing : ∀ g, raw g (insert j J) = 0
  read : ∀ g, ∀ H ⊂ insert j J, eval (Coeff.pi p t) (raw g) H =
    shifted F u v (actSign p t b) ρ x c H g
  cross : ∀ H ⊂ insert j J, Cross F u v (actSign p t b) ρ H (x H)

/-- The ordinary tests of §5 suffice for the entire table at once. -/
theorem cut_exists (out : j ∉ J) (reg : regular π V)
    (L : Submodule (Coeff.O p t) (GK k → V)) (I : Set (GK k))
    (τ : Fin l → Fin M → GK k) (list : Fin d → GK k)
    (detect : Detects π ρ L I list) (prec : #D ≤ n)
    (mono : ∀ H ⊂ D, Mono π τ list u v H x n)
    (good : ∀ H ⊂ D, Good F u v σ ρ L I τ x H) :
    Nonempty (Cut F u v b ρ x c j J) := by
  obtain ⟨raw,missing,read,_⟩ :=
    corner F u v σ ρ L I τ list x j J out reg detect prec mono good c
  exact ⟨⟨out,reg,raw,missing,read,fun H h => (good H h).1⟩⟩

namespace Cut
variable {F u v b ρ x c j J} (C : Cut F u v b ρ x c j J)

theorem coefficient (H : Finset (Fin l)) (hh : H ⊂ D) :
    diff X ∅ H = π^#H • (fun g => C.raw g H) :=
  recover_raw π X D C.raw C.read H hh

theorem equation (g h : GK k) (H : Finset (Fin l)) (hh : H ⊂ D) :
    factor π (slope F u v σ g) H (j::J.toList) • base F u v σ ρ ∅ g
      (eval π (C.raw h) H) - eval π (C.raw (g*h)) H + eval π (C.raw g) H = 0 := by
  have nd : (j::J.toList).Nodup := List.nodup_cons.mpr ⟨by simpa using C.out,J.nodup_toList⟩
  have sub : H ⊆ (j::J.toList).toFinset := by simpa using (Finset.ssubset_iff_subset_ne.mp hh).1
  have eq := action F u v σ ∅ H (by simp) _ nd sub g
  rw [empty_union] at eq
  rw [C.read _ _ hh,C.read _ _ hh,C.read _ _ hh,shifted_cross F u v σ ρ x c H (C.cross H hh) g h]
  simp only [base,LinearMap.smul_apply,← mul_smul,eq]
  abel

def facets : QACorner.Facets π j J (GK k) V where
  out := C.out
  regular := C.reg
  a := slope F u v σ
  law := law F u v σ
  base := base F u v σ ρ ∅
  raw := C.raw
  missing := C.missing
  proper g h H hh := by rw [C.equation g h H hh]; exact Submodule.zero_mem _

theorem rotation (ht : t ≤ m) :
    C.facets.Switch (p^(m+1)) (F.χ (vertex u v {j}) / F.χ (vertex u v ∅)) :=
  facets_switch F u v ht b C.facets (fun _ => rfl)

theorem continuous
    (lc : ∀ H ⊂ D, ∀ q : ℕ, IsLocallyConstant
      (fun g => (Submodule.Quotient.mk (X H g) : Dig π q V))) : C.facets.continuous := by
  intro H hh q g
  filter_upwards [(lc H hh q).eventually_eq g] with w hw
  change eval π (C.raw w) H - eval π (C.raw g) H ∈ multiples π q V
  rw [C.read w H hh,C.read g H hh]
  exact (Submodule.Quotient.eq _).mp hw

end Cut
end QAInterp
#print axioms QAInterp.cut_exists
#print axioms QAInterp.Cut.coefficient
#print axioms QAInterp.Cut.equation
#print axioms QAInterp.Cut.facets
#print axioms QAInterp.Cut.rotation
#print axioms QAInterp.Cut.continuous
