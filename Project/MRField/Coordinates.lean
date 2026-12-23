import MRField.LocalCondition
import MRField.Ordinary

/-!
# Restriction of an allowed cocycle to the splitting field of its character

The individual coordinates are ordinary Selmer cocycles. They retain
their full values, including any coboundaries.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

namespace Change
open Orbit
variable {k K J : Type} [Field k] [Field K] [Field J] [Algebra k K] [Algebra k J]
  (A : AbVar k) {p a : ℕ} [hp : Fact p.Prime] (φ : GK K →* Indices p a) (hc : IsLocallyConstant φ)
  (f : Lift k K J) (hf : ∀ g, φ (f.res g) = 1) {n : ℕ}

theorem killed (hc : IsLocallyConstant φ) (z : selmer A φ hc n) (g : GK K) :
    p ^ n • z.val.val g = 0 :=
  (ramified p a (pointAction A K) φ hc).killed ((selmer_iff A φ hc z.val n).mp z.prop g)

include hf in
theorem action_trivial (hc : IsLocallyConstant φ) (g : GK J) (X : fibre A p a J)
    (i : Indices p a) :
    ((model A (φ.comp f.res) (local_char f φ hc)).act g X).val i = A.act g (X.val i) := by
  change A.act g (X.val ((φ (f.res g))⁻¹ * i)) = _
  rw [hf,inv_one,one_mul]

def coord (hc : IsLocallyConstant φ) (hf : ∀ g, φ (f.res g) = 1)
    (z : selmer A φ hc n) (i : Indices p a) : A.Z J :=
  let y := pull A p a f z.val.val
  have hy := pull_cycles A f φ hc z.val.prop.1
  ⟨fun g => (y g).val i,hy.1.comp (fun t => t.val i),fun g t => by
    change (pull A p a f z.val.val (g*t)).val i = _
    rw [hy.2,AddSubgroup.coe_add,Pi.add_apply,action_trivial A φ f hf hc]⟩

def coordN (hc : IsLocallyConstant φ) (hf : ∀ g, φ (f.res g) = 1)
    (z : selmer A φ hc n) (i : Indices p a) : A.Zn J (p^n) :=
  ⟨coord A φ f hc hf z i,by
    change p ^ n • coord A φ f hc hf z i = 0
    apply Subtype.ext
    funext g
    change p ^ n • A.map f.top ((z.val.val (f.res g)).val i) = 0
    rw [← map_nsmul,show p ^ n • (z.val.val (f.res g)).val i = 0 from
        congrArg (fun w => w.val i) (killed A φ hc z (f.res g)),map_zero]⟩

variable [NumberField J]

include hf in
theorem local_coord (hc : IsLocallyConstant φ) (z : selmer A φ hc n)
    (i : Indices p a) (v : Place J) :
    ∃ Q, A.d v.Completion Q = A.resZ (v.lift k) (coord A φ f hc hf z i) := by
  let b := v.lift k
  let d := b.comp f
  have hd : ∀ g, φ (d.res g) = 1 := fun g => by rw [show d = b.comp f from rfl,Lift.res_comp,hf]
  obtain ⟨X,hX⟩ := z.val.prop.2 J f v
  refine ⟨X.val i,Subtype.ext (funext fun g => ?_)⟩
  have he := congrArg (fun z : GK v.Completion → fibre A p a v.Completion => (z g).val i) hX
  change ((model A (φ.comp d.res) (local_char d φ hc)).act g X).val i - X.val i =
    A.map d.top ((z.val.val (d.res g)).val i) at he
  rw [action_trivial A φ d hd hc] at he
  rw [A.d_apply,A.resZ_apply,he]
  change A.map (b.top.comp f.top) ((z.val.val ((b.comp f).res g)).val i) = _
  rw [Lift.res_comp,A.map_comp]
  rfl

def coords (hc : IsLocallyConstant φ) (hf : ∀ g, φ (f.res g) = 1)
    (z : selmer A φ hc n) (i : Indices p a) : Ordinary.selZ A J (p^n) :=
  ⟨coordN A φ f hc hf z i, (A.mem_sel_iff J (p^n) _).mpr <|
    (A.mkClass_mem_Sha_iff _).mpr <| local_coord A φ f hf hc z i⟩

end Change
end MRField
#print axioms MRField.Change.coords
