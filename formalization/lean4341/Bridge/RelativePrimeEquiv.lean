import Bridge.RelativePrime
import Bridge.RelativeScalars
import Bridge.NorthCokernel

/-!
# The first primitive layer and the signed absolute Selmer group

The point equivalence transports all local geometric tests. The additive
cohomology comparison becomes linear over the completed ring because
it intertwines forward rotation on representatives.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6200

namespace ECPoints.RelativeTwist.Prime
open Function Selmer
open Selmer.SwitchRing.Frame
open scoped Fin.CommRing Classical

variable (p : Nat.Primes)
local notation "D" => Fin (p.val ^ (0+1))
local notation "B" => kernel (pow_succ p.val 0)
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Global.NorthBridge.Signed ECPoints.PadicChart Selmer.KummerPreimage
variable (E : WeierstrassCurve ℚ) (χ : Additive GQ →+ Fin p.val)
local notation "β" => raise p χ

open FibreSubgroup Topology ECPoints.Global.NorthBridge
variable (K : Coef.Model p.val p.val)
local notation "C" => K.C
local notation "M" => absoluteModule E p (C)
local notation "H" => absoluteRep E p (C) χ
local notation "L" => rep (B) E p (β)
local notation "S" => absoluteSelWith E p (C) χ
local notation "V" => sel (B) E p (β)

abbrev model : Coef.Model p.val (p.val^(0+1)) where
  A := K.A
  «C» := { K.C with root := by rw [pow_one p.val]; exact K.C.root }
  primitive := by change IsPrimitiveRoot K.C.u (p.val ^ 1); rw [pow_one]; exact K.primitive
  complete := K.complete

theorem signed_action :
    letI := M
    ∀ g x, primary p E ((H) g x) = (L) g (primary p E x) := by
  let := M
  intro g x
  apply Subtype.ext
  rw [primary_val,absolute_rep_val,rep_val,primary_val]
  exact tuple_action p _ (Tate.act E) χ g x.val

def classes :
    letI := M
    H1 (H) (𝓝) ≃+ H1 (L) (𝓝) :=
  letI := M
  Transport.classes (H) (L) (primary p E) (signed_action p E χ K) (𝓝)

variable [E.IsElliptic]

theorem class_iff :
    letI := M
    ∀ x : H1 (H) (𝓝), x ∈ (S) ↔ classes p E χ K x ∈ (V) := by
  let := M
  intro x
  obtain ⟨z,rfl⟩ := (boundaries (H) (𝓝)).mkQ_surjective x
  rw [absolute_mem,classes,Transport.classes_mk,mem_sel]
  exact forall_congr' fun q => principal_iff p E χ q (fun g => z.val (loc q g))

def selAdd :
    letI := M
    (S) ≃+ (V) :=
  letI := M
  Transport.subgroup (classes p E χ K) (S).toAddSubgroup (V) (class_iff p E χ K)

theorem selAdd_val :
    letI := M
    ∀ x : S, (selAdd p E χ K x).val = classes p E χ K x.val :=
  letI := M
  fun _ => rfl


local notation "W" => selModule E p 0 (β) (model p K)

omit [E.IsElliptic] in
theorem class_root :
    letI := M
    ∀ x : H1 (H) (𝓝), classes p E χ K ((C).u • x) =
      rotateH (B) E p (β) 1 (classes p E χ K x) := by
  let := M
  intro x
  obtain ⟨z,rfl⟩ := (boundaries (H) (𝓝)).mkQ_surjective x
  rw [← map_smul,classes,Transport.classes_mk,Transport.classes_mk,rotateH_mk]
  apply congrArg
  apply Subtype.ext
  funext g
  apply Subtype.ext
  rw [rotateZ_apply,Transport.cocycles_apply,Transport.cocycles_apply,primary_val,primary_val]
  change tuple p (Tate.Geom E) ((C).u • z.val g).val = _
  rw [absolute_rotate E p (C),tuple_rotate]

theorem sel_root :
    letI := M
    letI := W
    ∀ x : S, selAdd p E χ K ((C).u • x) = (C).u • selAdd p E χ K x := by
  let := M
  let := W
  intro x
  change _ = (model p K).C.u • selAdd p E χ K x
  rw [scalar_root]
  apply Subtype.ext
  exact class_root p E χ K x.val

def selEquiv :
    letI := M
    letI := W
    (S) ≃ₗ[K.A] (V) :=
  letI := M
  letI := W
  { toAddEquiv := selAdd p E χ K
    map_smul' := PrimaryOrder.linear_of_root (C) ((C).digits ((C).prime p.property (Nat.card_zmod _)))
      (Signed.primary E p K χ) (selAdd p E χ K).toAddMonoidHom (sel_root p E χ K) }

end ECPoints.RelativeTwist.Prime

#print axioms ECPoints.RelativeTwist.Prime.class_iff
#print axioms ECPoints.RelativeTwist.Prime.selEquiv
