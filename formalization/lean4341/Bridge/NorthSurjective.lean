import Bridge.NorthSwitch

/-!
# Independent switching over the entire old restricted field

Use inertia at the second members of the pairs to vary the switch
coordinates while fixing the old field and the baseline character.
Inertia at any first member adds the remaining independent coordinate.
This gives simultaneous surjectivity on the old Galois group, the
baseline and the signed switch group.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate

open Additive Selmer.Primitive

open Selmer Selmer.SwitchRing Selmer.SwitchRing.Frame.Arithmetic
namespace Pairs
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
  {t : Set Nat.Primes} {ι : Type} (B : Pairs E p t ι)
  (χ : Additive (GKS (supQ t)) →+ Fin p.val)
  (hc : LC₁ (𝓝) (fun g => χ (ofMul g)))
local notation "R" => GKS (supQ B.support)
local notation "F" => Fin p.val

variable [Fintype ι]
open scoped Fin.CommRing

def fresh : Subgroup (R) where
  carrier := {g | Prime.project B.subset g = 1 ∧ B.base χ (ofMul g) = 0}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change Prime.project B.subset _ = 1 ∧ _ = _
    rw [map_mul,hx.1,hy.1,one_mul,ofMul_mul,map_add,hx.2,hy.2,add_zero]
    exact ⟨rfl,rfl⟩
  inv_mem' {x} hx := by
    change Prime.project B.subset _ = 1 ∧ _ = _
    rw [map_inv,hx.1,inv_one,ofMul_inv,map_neg,hx.2,neg_zero]
    exact ⟨rfl,rfl⟩

omit [Fintype ι] in
lemma projected_inertia {v : Nat.Primes} (hv : v ∉ t) {j : North.GLoc v}
    (hj : j ∈ North.inertia v) :
    Prime.project B.subset (Prime.loc point B.support v j) = 1 := by
  change Prime.loc point t v j = 1
  rw [← loc_square,π_inertia v hv j hj]

lemma second_fresh (i : ι) {j : North.GLoc (B.second i).q}
    (hj : j ∈ North.inertia (B.second i).q) :
    Prime.loc point B.support (B.second i).q j ∈ B.fresh χ := by
  refine ⟨B.projected_inertia (B.second_out i) hj,?_⟩
  have h := B.second_inertia χ 0 i hj
  simpa only [total_apply,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero] using h

lemma single_mem [DecidableEq ι] (i : ι) (x : F) :
    Multiplicative.ofAdd (Pi.single i x) ∈ (B.fresh χ).map (ν B.delta) := by
  obtain ⟨j,hj,hx⟩ := Mark.eta_onto (B.second i).split (B.second i).amplitude (-x)
  refine ⟨_,B.second_fresh χ i hj,Multiplicative.toAdd.injective ?_⟩
  funext l
  change -(B.delta l (ofMul (Prime.loc point B.support (B.second i).q j))) = (Pi.single i x : ι → F) l
  rw [delta,AddMonoidHom.sub_apply,right_loc,left_loc,
    (B.first l).char_other (B.apart l i).symm _ hj,sub_zero]
  by_cases he : l = i
  · subst l
    rw [Pi.single_eq_same]
    exact (congrArg Neg.neg hx).trans (neg_neg _)
  · have ne : (B.second i).q ≠ (B.second l).q := fun h => he (B.second_inj h.symm)
    rw [(B.second l).char_other ne _ hj,neg_zero,Pi.single_eq_of_ne he]

local notation "X" => Switches ι p.val

theorem switch_only (w : X) :
    ∃ g : R, (Prime.project B.subset g = 1 ∧ B.base χ (ofMul g) = 0) ∧ ν B.delta g = w := by
  have h := ((B.fresh χ).map (ν B.delta)).prod_mem (t := Finset.univ)
    (fun i _ => B.single_mem χ i (w.toAdd i))
  rw [← ofAdd_sum,Finset.univ_sum_single] at h
  exact h

theorem switches_onto : Surjective (ν B.delta) := by
  intro w
  obtain ⟨g,_,hg⟩ := B.switch_only 0 w
  exact ⟨g,hg⟩

theorem prescribe (i : ι) (x : F) (w : X) :
    ∃ g : R, Prime.project B.subset g = 1 ∧ B.base χ (ofMul g) = x ∧ ν B.delta g = w := by
  obtain ⟨j,hj,hx⟩ := Mark.eta_onto (B.first i).split (B.first i).amplitude x
  let g := Prime.loc point B.support (B.first i).q j
  have hg : B.base χ (ofMul g) = x := by
    have h := B.first_inertia χ 0 i hj
    have e : (B.first i).character (ofMul (North.loc (B.first i).q j)) = x := hx
    simpa only [g,total_apply,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,
      sub_zero,one_mul,e] using h
  have hp : Prime.project B.subset g = 1 := B.projected_inertia (B.first_out i) hj
  obtain ⟨u,⟨hu,he⟩,hw⟩ := B.switch_only χ ((ν B.delta g)⁻¹ * w)
  exact ⟨g*u,by rw [map_mul,hp,hu,one_mul],by rw [ofMul_mul,map_add,hg,he,add_zero],
    by rw [map_mul,hw,mul_inv_cancel_left]⟩

theorem joint (i : ι) (h : GKS (supQ t)) (x : F) (w : X) :
    ∃ g : R, Prime.project B.subset g = h ∧ B.base χ (ofMul g) = x ∧ ν B.delta g = w := by
  obtain ⟨a,rfl⟩ := (projection_quotient (includePlaces B.subset)).surjective h
  obtain ⟨b,hb,he,hw⟩ := B.prescribe χ i (x - B.base χ (ofMul a)) ((ν B.delta a)⁻¹ * w)
  exact ⟨a*b,by rw [map_mul,hb,mul_one],
    by rw [ofMul_mul,map_add,he,add_sub_cancel],by rw [map_mul,hw,mul_inv_cancel_left]⟩

theorem total_joint (i : ι) (e : ι → F) (h : GKS (supQ t)) (x : F) :
    ∃ g : R, Prime.project B.subset g = h ∧ total (B.base χ) B.delta e (ofMul g) = x := by
  obtain ⟨g,hg,hx,hw⟩ := B.joint χ i h x 1
  have hd := (unchanged _ _).mp hw
  exact ⟨g,hg,by simp only [total_apply,hx,hd,mul_zero,Finset.sum_const_zero,add_zero]⟩

theorem total_onto (i : ι) (e : ι → F) : Surjective (total (B.base χ) B.delta e) := by
  intro x
  obtain ⟨g,_,hg⟩ := B.total_joint χ i e 1 x
  exact ⟨ofMul g,hg⟩

omit [Fintype ι] in
lemma scalar_onto (c : F) (hc : c ≠ 0) (x : F) : ∃ y : F, c * y = x := by
  have h : ZMod.finEquiv p c ≠ 0 :=
    fun e => hc ((ZMod.finEquiv p).injective (e.trans (map_zero _).symm))
  refine ⟨(ZMod.finEquiv p).symm ((ZMod.finEquiv p c)⁻¹ * ZMod.finEquiv p x),
    (ZMod.finEquiv p).injective ?_⟩
  rw [map_mul,RingEquiv.apply_symm_apply,mul_inv_cancel_left₀ h]

theorem first_onto (e : ι → F) (i : ι) (h : e i ≠ 1) (x : F) :
    ∃ j ∈ North.inertia (B.first i).q, total (B.base χ) B.delta e
      (ofMul (Prime.loc point B.support (B.first i).q j)) = x := by
  obtain ⟨y,hy⟩ := scalar_onto (1-e i) (sub_ne_zero.mpr (Ne.symm h)) x
  obtain ⟨j,hj,hx⟩ := Mark.eta_onto (B.first i).split (B.first i).amplitude y
  exact ⟨j,hj,(B.first_inertia χ e i hj).trans ((congrArg ((1-e i) * ·) hx).trans hy)⟩

theorem second_onto (e : ι → F) (i : ι) (h : e i ≠ 0) (x : F) :
    ∃ j ∈ North.inertia (B.second i).q, total (B.base χ) B.delta e
      (ofMul (Prime.loc point B.support (B.second i).q j)) = x := by
  obtain ⟨y,hy⟩ := scalar_onto (e i) h x
  obtain ⟨j,hj,hx⟩ := Mark.eta_onto (B.second i).split (B.second i).amplitude y
  exact ⟨j,hj,(B.second_inertia χ e i hj).trans ((congrArg (e i * ·) hx).trans hy)⟩

end Pairs
end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.Pairs.switches_onto
#print axioms ECPoints.Global.NorthBridge.Pairs.joint
#print axioms ECPoints.Global.NorthBridge.Pairs.total_onto
#print axioms ECPoints.Global.NorthBridge.Pairs.first_onto
#print axioms ECPoints.Global.NorthBridge.Pairs.second_onto
