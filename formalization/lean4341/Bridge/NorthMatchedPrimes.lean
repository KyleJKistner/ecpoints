import Bridge.NorthKummerMarks

/-!
# Producing matching and locally trivial marked primes

Given any original quiet marking, prescribe its joint Frobenius action
at another prime, including the chosen radicals of the old primes. The
conjugating element changes all markings by a single scalar. For an
independently locally trivial marking take the p-th power of a silent
element in the derived group. This works without any assumption of
disjointness, including when p is three.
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

theorem frequently_near {P : North.GQ → Prop} (g : North.GQ) (hP : ∀ᶠ x in 𝓝 g, P x) :
    ∃ᶠ q : Nat.Primes in cofinite, ∃ a : North.GQ, P (a⁻¹ * Frob q * a) := by
  have h : Tendsto (fun x : GQ => g * absolute.symm x) (𝓝 1) (𝓝 g) := by
    have c : Continuous (fun x : GQ => g * absolute.symm x) :=
      continuous_const.mul absolute.continuous_invFun
    simpa only [map_one,mul_one] using c.tendsto 1
  obtain ⟨K,_,_,_,small⟩ := exists_galois_GK_subset Bottom (h.eventually hP)
  let f := (QuotientGroup.mk' (GK K)).comp absolute.toMulEquiv.toMonoidHom
  have hf : IsLocallyConstant f :=
    (ScalarCounts.lc_mk _ (isOpen_GK K)).comp_continuous absolute.continuous
  apply (frequently_frob f hf g).mono
  rintro q ⟨a,ha⟩
  let u := a⁻¹ * Frob q * a
  have hK : (absolute g)⁻¹ * absolute u ∈ GK K := QuotientGroup.eq.mp ha.symm
  have hp : P (g * absolute.symm ((absolute g)⁻¹ * absolute u)) := small hK
  refine ⟨a,?_⟩
  rw [map_mul,map_inv,ContinuousMulEquiv.symm_apply_apply,
    ContinuousMulEquiv.symm_apply_apply,mul_inv_cancel_left] at hp
  exact hp

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {q : Nat.Primes}
local notation "k" => ZMod p
local notation "V" => Leaf p
local notation "r" => Curve.residual E p

theorem silent_power (g : North.GQ) (h : Silent E p g) : Silent E p (g ^ p.val) := by
  let _ : CharP (Module.End k (V)) p.val :=
    CharP.of_ringHom_of_ne_zero (algebraMap k _) _ p.property.ne_zero
  have he : Injective ((r) g - 1 : Module.End k (V)) :=
    (injective_iff_map_eq_zero _).mpr (fun x hx =>
      (residual_silent_iff E p g).mp h x (sub_eq_zero.mp hx))
  apply (residual_silent_iff E p _).mpr
  intro x hx
  have hh : ((r) g - 1 : Module.End k (V)) ^ p.val = (r) (g^p.val) - 1 := by
    rw [sub_pow_char_of_commute p.val (Commute.one_right _),one_pow,map_pow]
  apply he.iterate p.val
  rw [← Module.End.pow_apply,← Module.End.pow_apply,hh,map_zero,LinearMap.sub_apply,
    hx,Module.End.one_apply,sub_self]

lemma split_iff (hv : q ≠ p) :
    North.cycl₁ p (Frob q) = 1 ↔ p.val ∣ q.val - 1 := by
  rw [← Units.val_inj,Units.val_one,Frob,North.cycl₁_frob hv.symm,
    ← Nat.modEq_iff_dvd' q.property.pos,← ZMod.natCast_eq_natCast_iff,Nat.cast_one,eq_comm]

variable {t : Set Nat.Primes} (ht : t.Finite)

include ht in
theorem frequently_test {P : North.GQ → Prop} (g : North.GQ) (silent : Silent E p g)
    (split : North.cycl₁ p g = 1) (hP : ∀ᶠ x in 𝓝 g, P x) :
    ∃ᶠ q : Nat.Primes in cofinite, q ∉ t ∧ Quiet E p q ∧ p.val ∣ q.val - 1 ∧
      ∃ a : North.GQ, P (a⁻¹ * Frob q * a) ∧
        ∀ v ∈ t, (a⁻¹ * Frob q * a) (Mark.radical p v) = g (Mark.radical p v) := by
  let _ := ht.fintype
  have H : ∀ᶠ x in 𝓝 g, P x ∧ (r) x = (r) g ∧
      North.cycl₁ p x = 1 ∧ ∀ v : t, x (Mark.radical p v.val) = g (Mark.radical p v.val) := by
    have hχ : IsLocallyConstant (North.cycl₁ p) := by
      rw [show (North.cycl₁ p : North.GQ → (ZMod p)ˣ) = modCyc p ∘ absolute from
        funext fun x => (absolute_modCyc p x).symm]
      exact (isLocallyConstant_modCyc p).comp_continuous absolute.continuous
    refine hP.and (((IsLocallyConstant.iff_eventually_eq _).mp
      (residual_lc E p) g).and (Eventually.and ?_ ?_))
    · exact ((IsLocallyConstant.iff_eventually_eq _).mp hχ g).mono (fun _ e => e.trans split)
    · exact eventually_all.mpr (fun v => North.eventually_eval ℚ g _)
  have notin : ∀ᶠ q : Nat.Primes in cofinite, q ∉ t :=
    show (tᶜᶜ).Finite by simpa only [compl_compl] using ht
  apply ((frequently_near g H).and_eventually
    (notin.and ((good_cofinite E).and (eventually_cofinite_ne p)))).mono
  rintro q ⟨⟨a,hp,hr,hχ,hm⟩,out,gq,ne⟩
  rw [map_mul,map_mul,map_inv,mul_comm (North.cycl₁ p a)⁻¹,mul_assoc,
    inv_mul_cancel,mul_one] at hχ
  refine ⟨out,⟨ne,gq,fixed_of_conj E p (Frob q) a ?_⟩,
    (split_iff p ne).mp hχ,a,hp,fun v hv => hm ⟨v,hv⟩⟩
  rw [hr]
  exact (residual_silent_iff E p g).mp silent


include ht in
theorem frequently_matching (hq : q ∉ t) (quiet : Quiet E p q)
    (split : p.val ∣ q.val - 1) (b : (ZMod p)ˣ) :
    ∃ᶠ w : Nat.Primes in cofinite, w ≠ q ∧ w ∉ t ∧ Quiet E p w ∧
      ∃ (d : p.val ∣ w.val - 1) (c : (ZMod p)ˣ), ∀ v ∈ t, ∀ j : North.GLoc v,
        Mark.eta split b (.ofMul (North.loc v j)) = Mark.eta d c (.ofMul (North.loc v j)) := by
  have h := frequently_test E p ht (Frob q)
    ((residual_silent_iff E p _).mpr quiet.fixed) ((split_iff p quiet.away).mpr split)
    (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  apply (h.and_eventually (eventually_cofinite_ne q)).mono
  rintro w ⟨⟨hw,hquiet,d,a,_,e⟩,ne⟩
  exact ⟨ne,hw,hquiet,d,b * (North.cycl₁ p a)⁻¹,fun v hv =>
    Mark.replacement split d b (fun h => hq (h ▸ hv)) (fun h => hw (h ▸ hv)) (e v hv)⟩

variable (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)

include odd hi ht in
theorem frequently_zero (m : ℕ) (hm : 0 < m) :
    ∃ᶠ q : Nat.Primes in cofinite, q ∉ t ∧ Quiet E p q ∧ q.val ≡ 1 [MOD m] ∧
      ∃ d : p.val ∣ q.val - 1, ∀ b : (ZMod p)ˣ, ∀ v ∈ t, ∀ j : North.GLoc v,
        Mark.eta d b (.ofMul (North.loc v j)) = 0 := by
  obtain ⟨g,hd,silent⟩ := silent_derived E p odd hi
  have split : North.cycl₁ p g = 1 := Selmer.Scalar.fixes_abelian hd (North.cycl₁ p)
  have fixed : residue m (g ^ p.val) = 1 := by
    rw [map_pow,Selmer.Scalar.fixes_abelian hd,one_pow]
  have h := frequently_test E p ht (g ^ p.val) (silent_power E p g silent)
    (by rw [map_pow,split,one_pow]) (P := fun x => residue m x = 1)
    (((IsLocallyConstant.iff_eventually_eq _).mp (residue_lc m) _).mono (fun _ h => h.trans fixed))
  apply (h.and_eventually (eventually_away m hm)).mono
  rintro q ⟨⟨hq,hquiet,d,a,hres,e⟩,hq'⟩
  refine ⟨hq,hquiet,?_,d,?_⟩
  · rw [map_mul,map_mul,map_inv,mul_comm (residue m a)⁻¹,mul_assoc,inv_mul_cancel,
      mul_one] at hres
    rw [← ZMod.natCast_eq_natCast_iff,← residue_frob m q hq',hres,Units.val_one,Nat.cast_one]
  · intro b v hv
    have ne : v ≠ q := fun h => hq (h ▸ hv)
    exact Mark.local_zero d b ne
      (Mark.conjugate_zero d ne (e v hv) (Mark.fixed_after_p split v))

end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.frequently_near
#print axioms ECPoints.Global.NorthBridge.silent_power
#print axioms ECPoints.Global.NorthBridge.frequently_matching
#print axioms ECPoints.Global.NorthBridge.frequently_zero
