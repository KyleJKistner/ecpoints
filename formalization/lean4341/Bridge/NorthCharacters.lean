import Bridge.NorthDensity
import Bridge.NorthQuotient
import Bridge.ProcyclicNorth
import Bridge.CurveModes

/-!
# Marked characters of prime conductor

For p dividing q−1 the p-th power residue character of conductor q
is normalized by the chosen embedding at q. Its arithmetic Frobenius
values satisfy the paper's marking congruence. It takes value one on
the distinguished tame generator and vanishes on all other inertia.
The final characters use exactly the additive groups of the signed frame.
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
namespace Mark
variable {p q v : Nat.Primes} (hpq : p.val ∣ q.val - 1)

def degree (p q : Nat.Primes) : ℕ := (q.val - 1) / p.val

include hpq in
lemma size : degree p q * p.val = q.val - 1 := Nat.div_mul_cancel hpq

include hpq in
lemma positive : 0 < degree p q := by
  have h := size hpq
  by_contra! bad
  rw [Nat.eq_zero_of_le_zero bad,zero_mul] at h
  exact (Nat.sub_pos_of_lt q.property.one_lt).ne h

include hpq in
lemma smaller : p.val < q.val :=
  lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt q.property.one_lt) hpq)
    (Nat.sub_lt q.property.pos one_pos)

include hpq in
lemma distinct : p ≠ q := fun e => (smaller hpq).ne (congrArg Subtype.val e)

include hpq in
lemma away : ¬ q.val ∣ p.val :=
  fun h => distinct hpq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp h).symm)

def root (p q : Nat.Primes) : North.kL q := North.small q (North.via q (North.zeta p.val))

include hpq in
lemma primitive : IsPrimitiveRoot (root p q) p.val :=
  North.primitive_small_zeta (away hpq)

def symbol (p q : Nat.Primes) (u : (ZMod q)ˣ) :=
  (algebraMap (ZMod q) (North.kL q) u.val) ^ degree p q

include hpq in
lemma symbol_root (u : (ZMod q)ˣ) : symbol p q u ^ p.val = 1 := by
  rw [symbol,← pow_mul,size hpq,← map_pow,ZMod.pow_card_sub_one_eq_one u.ne_zero,map_one]

include hpq in
lemma exists_coordinate (u : (ZMod q)ˣ) :
    ∃ a : ZMod p, root p q ^ a.val = symbol p q u := by
  obtain ⟨i,_,e⟩ := (primitive hpq).eq_pow_of_pow_eq_one (symbol_root hpq u)
  exact ⟨i,(North.root_nat (primitive hpq).pow_eq_one i).trans e⟩

def coordinate (u : (ZMod q)ˣ) : ZMod p := (exists_coordinate hpq u).choose

lemma coordinate_spec (u : (ZMod q)ˣ) :
    root p q ^ (coordinate hpq u).val = symbol p q u :=
  (exists_coordinate hpq u).choose_spec

def powerCharacter : (ZMod q)ˣ →* Multiplicative (ZMod p) where
  toFun u := Multiplicative.ofAdd (coordinate hpq u)
  map_one' := by
    change Multiplicative.ofAdd (coordinate hpq 1) = Multiplicative.ofAdd 0
    apply congrArg Multiplicative.ofAdd
    apply North.root_injective (primitive hpq)
    dsimp only
    rw [coordinate_spec,ZMod.val_zero,pow_zero,symbol,Units.val_one,map_one,one_pow]
  map_mul' u v := by
    change Multiplicative.ofAdd (coordinate hpq (u*v)) =
      Multiplicative.ofAdd (coordinate hpq u + coordinate hpq v)
    apply congrArg Multiplicative.ofAdd
    apply North.root_injective (primitive hpq)
    dsimp only
    rw [North.root_add (primitive hpq).pow_eq_one,coordinate_spec,coordinate_spec,coordinate_spec,
      symbol,symbol,symbol,Units.val_mul,map_mul,mul_pow]

def north : North.GQ →* Multiplicative (ZMod p) :=
  (powerCharacter hpq).comp (North.cycl₁ q)

lemma north_lc : IsLocallyConstant (north hpq) := by
  have h : IsLocallyConstant (North.cycl₁ q) := by
    rw [show (North.cycl₁ q : North.GQ → (ZMod q)ˣ) = modCyc q ∘ absolute from
      funext fun g => (absolute_modCyc q g).symm]
    exact (isLocallyConstant_modCyc q).comp_continuous absolute.continuous
  exact h.comp (powerCharacter hpq)

lemma marking (g : North.GQ) :
    root p q ^ (north hpq g).toAdd.val = symbol p q (North.cycl₁ q g) :=
  coordinate_spec hpq _

theorem own :
    (north hpq (North.loc q (North.tau q))).toAdd = 1 := by
  apply North.root_injective (primitive hpq)
  dsimp only
  rw [marking,North.root_one (primitive hpq).pow_eq_one,symbol,North.cycl₁_tau,
    ← North.small_pow,← map_pow,← size hpq,North.zeta_pow (positive hpq).ne']
  rfl

theorem other (hne : v ≠ q) {i : North.GLoc v} (hi : i ∈ North.inertia v) :
    north hpq (North.loc v i) = 1 := by
  have hd : ¬ v.val ∣ q.val :=
    fun h => hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.property q.property).mp h))
  have ht : North.cycl₁ q (North.loc v i) = 1 := by
    rw [← absolute_modCyc,absolute_loc]
    rw [local_inertia_eq] at hi
    exact modCyc_inertia (point v) hi hd
  rw [north,MonoidHom.comp_apply,ht,map_one]

theorem frobenius (hne : v ≠ q) :
    root p q ^ (north hpq (Frob v)).toAdd.val = (v.val : North.kL q) ^ degree p q := by
  rw [marking,symbol,Frob,North.cycl₁_frob hne.symm,map_natCast]

theorem onto (a : ZMod p) :
    ∃ i ∈ North.inertia q, (north hpq (North.loc q i)).toAdd = a := by
  refine ⟨North.tau q ^ a.val,(North.inertia q).pow_mem (North.tau_mem q) _,?_⟩
  rw [map_pow,map_pow,toAdd_pow,own,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

open Additive Selmer.Primitive

def oriented {G : Type*} [Group G] (c : G →* Multiplicative (ZMod p))
    (a : (ZMod p)ˣ) : Additive G →+ Fin p where
  toFun g := (ZMod.finEquiv p).symm (a.val * (c g.toMul).toAdd)
  map_zero' := by simp
  map_add' x y := by simp only [toMul_add,map_mul,toAdd_mul,mul_add,map_add]

lemma oriented_lc {G : Type*} [Group G] [TopologicalSpace G]
    (c : G →* Multiplicative (ZMod p)) (hc : IsLocallyConstant c) (a : (ZMod p)ˣ) :
    LC₁ (𝓝) (fun g => oriented c a (ofMul g)) :=
  (IsLocallyConstant.iff_eventually_eq _).mp
    (hc.comp fun x => (ZMod.finEquiv p).symm (a.val * x.toAdd))

variable (a : (ZMod p)ˣ)

def eta : Additive North.GQ →+ Fin p := oriented (north hpq) a

lemma eta_value (g : North.GQ) :
    ZMod.finEquiv p (eta hpq a (ofMul g)) = a.val * (north hpq g).toAdd :=
  (ZMod.finEquiv p).apply_symm_apply _

theorem eta_lc : LC₁ (𝓝) (fun g => eta hpq a (ofMul g)) :=
  oriented_lc _ (north_lc hpq) a

theorem eta_own : eta hpq a (ofMul (North.loc q (North.tau q))) =
    (ZMod.finEquiv p).symm a.val := by
  apply (ZMod.finEquiv p).injective
  rw [eta_value,own,mul_one,RingEquiv.apply_symm_apply]

theorem eta_other (hne : v ≠ q) {i : North.GLoc v} (hi : i ∈ North.inertia v) :
    eta hpq a (ofMul (North.loc v i)) = 0 := by
  apply (ZMod.finEquiv p).injective
  rw [eta_value,other hpq hne hi,toAdd_one,mul_zero,map_zero]

theorem eta_onto (x : Fin p) :
    ∃ i ∈ North.inertia q, eta hpq a (ofMul (North.loc q i)) = x := by
  obtain ⟨i,hi,e⟩ := onto hpq (a.val⁻¹ * ZMod.finEquiv p x)
  refine ⟨i,hi,(ZMod.finEquiv p).injective ?_⟩
  rw [eta_value,e,mul_inv_cancel_left₀ a.ne_zero]

theorem ramifies_iff :
    (∃ i ∈ North.inertia v, eta hpq a (ofMul (North.loc v i)) ≠ 0) ↔ v = q := by
  constructor
  · rintro ⟨i,hi,ne⟩
    exact by_contra fun hn => ne (eta_other hpq a hn hi)
  · rintro rfl
    refine ⟨North.tau _,North.tau_mem _,?_⟩
    intro e
    have f := congrArg (ZMod.finEquiv p) e
    rw [eta_value,own,mul_one,map_zero] at f
    exact a.ne_zero f

variable {s : Set Nat.Primes} (hqs : q ∈ s)

include hqs in
lemma allowed : Unramified s (north hpq) :=
  fun v hv _ hi => other hpq (v := v) (fun h => hv (h ▸ hqs)) hi

def etaAt : Additive (GKS (supQ s)) →+ Fin p :=
  oriented (factor _ (north_lc hpq) (allowed hpq hqs)) a

theorem etaAt_lc : LC₁ (𝓝) (fun g => etaAt hpq a hqs (ofMul g)) :=
  oriented_lc _ (factor_lc _ _ _) a

theorem etaAt_π (g : North.GQ) : etaAt hpq a hqs (ofMul (π s g)) = eta hpq a (ofMul g) := by
  change (ZMod.finEquiv p).symm (a.val *
    (factor _ (north_lc hpq) (allowed hpq hqs) (π s g)).toAdd) = _
  rw [factor_π]
  rfl

theorem etaAt_loc (v : Nat.Primes) (g : North.GLoc v) :
    etaAt hpq a hqs (ofMul (Prime.loc point s v g)) = eta hpq a (ofMul (North.loc v g)) := by
  rw [← loc_square,etaAt_π]

lemma local_of_frob {c d : Additive North.GQ →+ Fin p}
    (lc : LC₁ (𝓝) (fun g => c (ofMul g))) (ld : LC₁ (𝓝) (fun g => d (ofMul g)))
    (inert : ∀ i ∈ North.inertia v, c (ofMul (North.loc v i)) = d (ofMul (North.loc v i)))
    (frob : c (ofMul (Frob v)) = d (ofMul (Frob v))) (j : North.GLoc v) :
    c (ofMul (North.loc v j)) = d (ofMul (North.loc v j)) := by
  let r := fun g : North.GQ => (c (ofMul g),d (ofMul g))
  have lr : IsLocallyConstant (r ∘ North.loc v) :=
    (((IsLocallyConstant.iff_eventually_eq _).mpr lc).prodMk
      ((IsLocallyConstant.iff_eventually_eq _).mpr ld)).comp_continuous (North.continuous_loc v)
  obtain ⟨n,i,hi,h⟩ := north_generates v j _
    ((IsLocallyConstant.iff_eventually_eq _).mp lr j)
  have eq : r (North.loc v (North.frob v ^ n * i)) = r (North.loc v j) := h
  change (r (North.loc v j)).1 = (r (North.loc v j)).2
  rw [← eq]
  dsimp only [r]
  rw [map_mul,map_pow,ofMul_mul,ofMul_pow,map_add,map_add,map_nsmul,map_nsmul,inert i hi]
  exact congrArg (fun x : Fin p => n • x + d (ofMul (North.loc v i))) frob

theorem local_match {q' : Nat.Primes} (hpq' : p.val ∣ q'.val - 1) (a' : (ZMod p)ˣ)
    (hv : v ≠ q) (hv' : v ≠ q')
    (eq : a.val * (north hpq (Frob v)).toAdd = a'.val * (north hpq' (Frob v)).toAdd)
    (j : North.GLoc v) :
    eta hpq a (ofMul (North.loc v j)) = eta hpq' a' (ofMul (North.loc v j)) := by
  apply local_of_frob (eta_lc hpq a) (eta_lc hpq' a') _ _ j
  · intro i hi
    rw [eta_other hpq a hv hi,eta_other hpq' a' hv' hi]
  · apply (ZMod.finEquiv p).injective
    rw [eta_value,eta_value,eq]

theorem local_zero (hv : v ≠ q) (eq : (north hpq (Frob v)).toAdd = 0)
    (j : North.GLoc v) : eta hpq a (ofMul (North.loc v j)) = 0 := by
  apply local_of_frob (eta_lc hpq a) (d := 0)
    (fun _ => Eventually.of_forall (fun _ => rfl)) _ _ j
  · exact fun _ hi => eta_other hpq a hv hi
  · change eta hpq a (ofMul (Frob v)) = 0
    apply (ZMod.finEquiv p).injective
    rw [eta_value,eq,mul_zero,map_zero]

end Mark
end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.Mark.frobenius
#print axioms ECPoints.Global.NorthBridge.Mark.ramifies_iff
#print axioms ECPoints.Global.NorthBridge.Mark.etaAt_loc
#print axioms ECPoints.Global.NorthBridge.Mark.local_match
#print axioms ECPoints.Global.NorthBridge.Mark.local_zero
