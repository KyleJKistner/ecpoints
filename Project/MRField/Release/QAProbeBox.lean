import MRField.Release.QAProbeReduction
import MRField.Release.QAProbeTwin

/-! Building an expansion box from an integral action and actual
projected coefficients. Both group actions are induced from the lattice.
The pairing is the coefficient of J of the residual product. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace QAProbe
open MRChecks MRChecks.Power MRChecks.Action MRChecks.Interpolation
open MRChecks.Layout Finset

variable {G R ι U V : Type} [Group G] [CommRing R] [DecidableEq ι]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] {π : R}
    {p l : ℕ} {z : ι} {J : Finset ι}

namespace GridAction
variable (D : GridAction G π ι U)

/-- The vertex equation is an equality in the integral lattice.
The formal completion at the missing vertex uses zero top coefficient. -/
structure Coefficients (z : ι) (J : Finset ι) where
  raw : G → Finset ι → U
  missing : ∀ g, raw g (insert z J) = 0
  proper : ∀ g h, ∀ I ⊂ insert z J,
      eval π (raw (g*h)) I =
      D.twist (z::J.toList) I g (eval π (raw h) I) + eval π (raw g) I

def atCoeff (J H : Finset ι) : ModPi.Table J V →+ V :=
  if h : H ⊆ J then AddMonoidHom.mk' (fun x => x ⟨H,mem_powerset.mpr h⟩) (by intros; rfl)
  else 0

variable (reg : regular π U) (C : ModPi π U V) [Module (ZMod p) V]

def side (out : z ∉ J) (q : R →+* ZMod p) (zero : q π = 0)
    (res : ∀ (d : R) (v : V), q d • v = d • v) (f : D.Coefficients z J) :
    Side G π p z J V :=
  letI := (C.polynomial D reg J).action
  letI := (D.upper z J).action
  { M := ModPi.Table J V
    T := High π (#J+2) U
    box :=
      { out := out
        U := U
        V := V
        regular := reg
        killed := C.killed
        scalar := q
        zero := zero
        red := C.red
        pack := fun v H => v H.val
        read := atCoeff J
        unique := by
          intro x y h
          funext H
          have hi := mem_powerset.mp H.prop
          have e := h H.val hi
          rw [atCoeff,dite_eq_left hi] at e
          exact e
        coeff := by
          intro v H hH
          rw [atCoeff,dite_eq_left hH]
          rfl
        respects := by
          intro H hH d v
          rw [atCoeff,dite_eq_left hH]
          exact res d _
        hi := hi π (#J+2) U
        kills := fun u => (hi_zero _ _ u).mpr
        a := D.a
        law := D.law
        base := D.base
        old_action := by
          intro g v H hH
          rw [atCoeff,dite_eq_left hH]
          exact C.old_action D reg J g v ⟨H,mem_powerset.mpr hH⟩
        upper_action := D.upper_action z J
        raw := f.raw
        missing := f.missing
        proper := by
          intro g h I hI
          change D.twist (z::J.toList) I g (eval π (f.raw h) I) -
            eval π (f.raw (g*h)) I + eval π (f.raw g) I ∈ _
          rw [f.proper g h I hI,sub_add_eq_sub_sub,sub_self,zero_sub,neg_add_cancel]
          exact Submodule.zero_mem _ }
    coord := AddMonoidHom.id V
    inj := Function.injective_id
    sur := C.sur }

end GridAction

namespace Twin
variable [Fact p.Prime] {Λ : Type} {W : Plan p l Λ} {j : Fin l}

def ofSides (X : Side G π p j W.J W.V) (Y : Side G π p j W.J W.W) : Twin G π j W where
  X := X
  Y := Y
  B := AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
    (fun y => ∑ H ∈ W.J.powerset,
      β W (X.coord (X.box.read H x)) (Y.coord (Y.box.read (W.J \ H) y)))
    (by intro y y'; simp only [map_add,sum_add_distrib]))
    (by
      intro x x'
      apply AddMonoidHom.ext
      intro y
      simp only [AddMonoidHom.mk'_apply,map_add,AddMonoidHom.add_apply,sum_add_distrib])
  product := by intros; rfl

end Twin
end QAProbe

#print axioms QAProbe.GridAction.side
#print axioms QAProbe.Twin.ofSides
