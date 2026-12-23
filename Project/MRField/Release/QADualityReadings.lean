import MRField.Release.QADualityPiece

/-!
# Reuse the detecting list and digit colors of the full trace module

No new estimate for residual Selmer groups is made here. The saturated
inclusion of the projected lattice is injective on all digits. It maps
the residual cochains of QAInterp into the original residual group,
so a detecting list for the latter works unchanged.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7800
namespace QADuality
open MRField Orbit SAV QAInterp MRChecks.Power MRScout.Lattice
open scoped Classical
variable {k : Type} [Field k] (A : SAV.AbVar k) {p a : ℕ} [hp : Fact p.Prime]
local notation "G" => GK k
local notation "Y" => QAInterp.Trace A p a
local notation "V" => Change.fibre A p a k
local notation "X" => Tors A p a k
local notation "D" => Change.D A p a k
local notation "E" => param A p a k
local notation "R" => Coeff.O p a
local notation "ϖ" => Coeff.pi p a
local notation "ρ" => QAInterp.rep (pointAction A k) p a
local notation "γ" => untwisted (pointAction A k) p a

namespace Piece
variable {A} (C : Piece A p a)
    {W : Type} (places : W → Set (GK k)) (ψ : W → GK k → Indices p a)
    (I : Set (GK k))

def pool := QAInterp.residual (T := ↥C.lattice) ϖ C.representation (C.localTests places ψ) I

theorem in_pool {z : G → Dig ϖ 1 C.lattice} (hz : z ∈ C.pool places ψ I) :
    (fun g => C.digitMap 1 (z g)) ∈ QAInterp.residual ϖ ρ (conditions A places ψ) I := by
  obtain ⟨x,⟨⟨hl,hi⟩,he⟩,rfl⟩ := Submodule.mem_map.mp hz
  refine Submodule.mem_map.mpr ⟨C.coeCochain x,⟨⟨?_,?_⟩,?_⟩,rfl⟩
  · obtain ⟨y,⟨m,hy⟩,w,hw,h⟩ := Submodule.mem_sup.mp hl
    refine Submodule.mem_sup.mpr ⟨C.coeCochain y,⟨m,?_⟩,C.coeCochain w,?_,?_⟩
    · rw [← map_smul]
      exact hy
    · obtain ⟨u,rfl⟩ := hw
      exact ⟨C.coeCochain u,map_smul _ _ _⟩
    · rw [← map_add,h]
  · apply (Submodule.mem_iInf _).mpr
    intro g
    apply (Submodule.mem_iInf _).mpr
    intro hg
    exact (C.multiples_iff (x g) 1).mpr
      ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hi g) hg)
  · apply (Submodule.mem_iInf _).mpr
    intro g
    apply (Submodule.mem_iInf _).mpr
    intro h
    exact (C.multiples_iff (C.representation g (x h) + (x g - x (g*h))) 1).mpr
      ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp he g) h)

theorem detects {d : ℕ} {list : Fin d → GK k}
    (h : Detects ϖ ρ (conditions A places ψ) I list) :
    Detects (T := ↥C.lattice) ϖ C.representation (C.localTests places ψ) I list := by
  intro z hz ez
  have e := h _ (C.in_pool places ψ I hz) (fun i => by rw [ez i,map_zero])
  funext g
  exact C.digit_injective 1 ((congrFun e g).trans (map_zero _).symm)

variable {l M d n : ℕ} (τ : Fin l → Fin M → GK k) (list : Fin d → GK k)

theorem color_iff (u v : Fin l → Fin M) (x y : G → C.lattice) :
    color ϖ τ list n u (C.coeCochain x) = color ϖ τ list n v (C.coeCochain y) ↔
    color ϖ τ list n u x = color ϖ τ list n v y := by
  constructor
  · intro h
    exact Prod.ext (funext fun i => C.digit_injective n (congrFun (congrArg Prod.fst h) i))
      (funext fun j => C.digit_injective n (congrFun (congrArg Prod.snd h) j))
  · intro h
    exact Prod.ext (funext fun i => congrArg (C.digitMap n) (congrFun (congrArg Prod.fst h) i))
      (funext fun j => congrArg (C.digitMap n) (congrFun (congrArg Prod.snd h) j))

theorem mono_iff (u v : Fin l → Fin M) (B : Finset (Fin l)) (x : Finset (Fin l) → G → C.lattice) :
    QAInterp.Mono ϖ τ list u v B (fun s => C.coeCochain (x s)) n ↔
      QAInterp.Mono ϖ τ list u v B x n :=
  ⟨fun h s hs t ht => (C.color_iff τ list _ _ _ _).mp (h s hs t ht),
   fun h s hs t ht => (C.color_iff τ list _ _ _ _).mpr (h s hs t ht)⟩

end Piece
end QADuality
#print axioms QADuality.Piece.in_pool
#print axioms QADuality.Piece.detects
#print axioms QADuality.Piece.color_iff
#print axioms QADuality.Piece.mono_iff
