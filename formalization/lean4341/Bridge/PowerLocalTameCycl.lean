import OAI.NumberTheory.RankCircuits.XL.North.Current

/-!
# Tame rational inertia in an abelian p-group

At q different from p the wild image is both a p-group and a q-group.
The distinguished tame lift has image of order dividing q−1 by the
Frobenius relation. Pair the character with the mod-q cyclotomic
character to write both values as powers with the same exponent.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 3600
namespace ECPoints.PowerLocal.TameCycl
open OAI.NumberTheory.RankCircuits.XL North
open scoped Topology Classical

variable {G : Type*} [CommGroup G]
  (p q : Nat.Primes) (hne : q ≠ p) (hp : IsPGroup p.val G)
  (f : North.GQ →* G) (lc : IsLocallyConstant f)

include hne hp lc in
theorem wild_one (g : GLoc q) (hg : g ∈ wild q) : f (North.loc q g) = 1 := by
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  let ρ := f.comp (North.loc q)
  have hq := wild_image_pro_p ρ (lc.continuous.comp (North.continuous_loc q))
  let x : (wild q).map ρ := ⟨ρ g,g,hg,rfl⟩
  obtain ⟨a,ha⟩ := hp x.val
  obtain ⟨b,hb⟩ := hq x
  have hb' : x.val ^ (q.val ^ b) = 1 := congrArg Subtype.val hb
  have cop := Nat.coprime_pow_primes a b p.property q.property
    (show p.val ≠ q.val from fun e => hne (Subtype.ext e.symm))
  have hd := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr ha) (orderOf_dvd_iff_pow_eq_one.mpr hb')
  rw [cop.gcd_eq_one] at hd
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)

theorem tau_order : f (North.loc q (tau q)) ^ (q.val - 1) = 1 := by
  let ρ := f.comp (North.loc q)
  have e := congrArg ρ (frob_mul_tau q)
  rw [map_mul,map_mul,map_pow,mul_comm (ρ (North.frob q))] at e
  have h : ρ (tau q) = ρ (tau q) ^ q.val := mul_right_cancel e
  change ρ (tau q) ^ (q.val - 1) = 1
  apply mul_right_cancel (b := ρ (tau q))
  rw [← pow_succ,Nat.sub_add_cancel q.property.pos,one_mul]
  exact h.symm

variable [Finite G]

include hne hp lc in
theorem joint_power (g : GLoc q) (hg : g ∈ inertia q) :
    ∃ n : ℕ, f (North.loc q (tau q)) ^ n = f (North.loc q g) ∧
      North.cycl₁ q (North.loc q (tau q)) ^ n = North.cycl₁ q (North.loc q g) := by
  let ρ := (f.comp (North.loc q)).prod ((North.cycl₁ q).comp (North.loc q))
  let A := Subgroup.zpowers (ρ (tau q))
  let H := A.comap ρ
  have c : IsLocallyConstant (North.cycl₁ q) :=
    (IsLocallyConstant.iff_continuous _).mpr (continuous_cycl₁ q)
  have lr : IsLocallyConstant ρ :=
    (lc.prodMk c).comp_continuous (North.continuous_loc q)
  have closed : IsClosed (H : Set (GLoc q)) :=
    isOpen_compl_iff.mp (lr (A : Set (G × (ZMod q.val)ˣ))ᶜ)
  have van : wild q ≤ H := by
    intro i hi
    have e : ρ i = 1 :=
      Prod.ext (wild_one p q hne hp f lc i hi) (cycl₁_wild q hi)
    exact show ρ i ∈ A by rw [e]; exact A.one_mem
  have mem : ρ g ∈ A :=
    inertia_generates q H closed van (Subgroup.mem_zpowers _) hg
  obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp
    ((isOfFinOrder_of_finite (ρ (tau q))).mem_powers_iff_mem_zpowers.mpr mem)
  exact ⟨n,congrArg Prod.fst hn,congrArg Prod.snd hn⟩

include hne hp lc in
theorem kernel (g : GLoc q) (hg : g ∈ inertia q)
    (triv : North.cycl₁ q (North.loc q g) = 1) : f (North.loc q g) = 1 := by
  obtain ⟨n,hf,hχ⟩ := joint_power p q hne hp f lc g hg
  have prim := IsPrimitiveRoot.coe_units_iff.mp (primitive_cycl₁_tau q)
  have hd : q.val - 1 ∣ n := (prim.pow_eq_one_iff_dvd n).mp (hχ.trans triv)
  obtain ⟨b,rfl⟩ := hd
  rw [← hf,pow_mul,tau_order,one_pow]

end ECPoints.PowerLocal.TameCycl

#print axioms ECPoints.PowerLocal.TameCycl.wild_one
#print axioms ECPoints.PowerLocal.TameCycl.tau_order
#print axioms ECPoints.PowerLocal.TameCycl.joint_power
#print axioms ECPoints.PowerLocal.TameCycl.kernel
