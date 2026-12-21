import Bridge.ProcyclicPoints

/-!
# The Tate tower over the quotient unramified outside the support

The inclusion of the subgroup of geometric points fixed by the omitted
inertia groups identifies every p-power level with that of the original
absolute tower. At level one we use the same ordered coordinate map as
the residual representation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Arithmetic (supQ)
open Selmer.SwitchRing.Frame.Arithmetic
open Function Topology

section Kernel
variable {B : Type} [AddCommGroup B] (A : AddSubgroup B)
  (u : AddMonoid.End A) (v : AddMonoid.End B)
  (compat : ∀ x : A, (u x).val = v x.val)
  (full : ∀ x : B, v x = 0 → x ∈ A)

private noncomputable def insideKernel : u.ker ≃+ v.ker where
  toFun x := ⟨x.val.val,AddMonoidHom.mem_ker.mpr
    ((compat x.val).symm.trans (congrArg Subtype.val (AddMonoidHom.mem_ker.mp x.property)))⟩
  invFun y := ⟨⟨y.val,full _ (AddMonoidHom.mem_ker.mp y.property)⟩,
    AddMonoidHom.mem_ker.mpr (Subtype.ext
      ((compat _).trans (AddMonoidHom.mem_ker.mp y.property)))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

end Kernel

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)

noncomputable def firstEquiv :
    (p.val : AddMonoid.End (unramifiedPoints E s)).ker ≃+
      (p.val : AddMonoid.End (Tate.Geom E)).ker :=
  insideKernel _ _ _ (fun P => by
    rw [AddMonoid.End.natCast_apply,AddMonoid.End.natCast_apply]; rfl)
    (fun _ h => by
      rw [AddMonoid.End.natCast_apply] at h
      exact divide_mem E p hp good (h.symm ▸ (unramifiedPoints E s).zero_mem))

noncomputable def tateData : TateData p.val (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
    (geomAction E s) (𝓝) where
  prime := (Tate.data E p).prime
  size := (Tate.data E p).size
  ker := (Tate.data E p).ker
  uniform := (Tate.data E p).uniform
  complete := (Tate.data E p).complete
  orbit := geomAction_orbit E s
  divisible := unramified_divisible E p hp good
  first := (Tate.data E p).first.trans (firstEquiv E p hp good).symm

local notation "D" => tateData E p hp good

theorem first_val (x : Leaf p) :
    ((D).first x).val.val = ((Tate.data E p).first x).val := rfl

theorem first_action (g : GKS (supQ s)) (x : Leaf p) :
    geomAction E s g ((D).first x).val =
      ((D).first (action E p (allowed_good E p hp good) g x)).val := by
  obtain ⟨g,rfl⟩ := π_surjective s g
  apply Subtype.ext
  rw [geomAction_val,first_val,action_π,first_val]
  exact Tate.residual_action E p g x

lemma lift_phi (x : unramifiedPoints E s) :
    ((D).tower.φ x).val = (Tate.data E p).tower.φ x.val := by
  rw [(D).phi,(Tate.data E p).phi]
  rfl

lemma lift_phi_pow (n : ℕ) (x : unramifiedPoints E s) :
    (((D).tower.φ ^ n) x).val = ((Tate.data E p).tower.φ ^ n) x.val := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n h =>
    rw [pow_succ',pow_succ']
    exact (lift_phi E p hp good _).trans (congrArg _ h)


noncomputable def levelEquiv (n : ℕ) :
    (D).torsion n ≃+ Tate.Level E p n :=
  insideKernel _ _ _ (lift_phi_pow E p hp good n)
    (fun x h => torsion_mem E p hp good n ((Tate.power E p n x).symm.trans h))

theorem level_val (n : ℕ) (x : (D).torsion n) :
    (levelEquiv E p hp good n x).val = x.val.val := rfl

theorem level_translate (n : ℕ) (g : North.GQ) (x : (D).torsion n) :
    levelEquiv E p hp good n ((D).translate n (π s g) x) =
      (Tate.data E p).translate n g (levelEquiv E p hp good n x) :=
  Subtype.ext (geomAction_val E s g x.val)

theorem level_descend (n : ℕ) (x : (D).torsion (n+1)) :
    levelEquiv E p hp good n ((D).descend n x) =
      (Tate.data E p).descend n (levelEquiv E p hp good (n+1) x) :=
  Subtype.ext (lift_phi E p hp good x.val)

omit [E.IsElliptic] in
theorem geomAction_loc (q : Nat.Primes) (j : North.GLoc q) (x : unramifiedPoints E s) :
    (geomAction E s (Prime.loc point s q j) x).val = Tate.act E (North.loc q j) x.val := by
  rw [← loc_square,geomAction_val]

end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.tateData
#print axioms ECPoints.Global.NorthBridge.first_action
#print axioms ECPoints.Global.NorthBridge.levelEquiv
#print axioms ECPoints.Global.NorthBridge.level_translate
#print axioms ECPoints.Global.NorthBridge.geomAction_loc
