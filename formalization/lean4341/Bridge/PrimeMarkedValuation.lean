import Bridge.PrimeMarkedBrauer

/-!
# The actual discrete valuation and unramified Kummer factors

On elements fixed by inertia the integer is determined by the absolute
norm, normalized at the rational uniformizer. At a marked prime the p-th
roots of a fixed unit have unramified Kummer character. Hence the local
Kummer character of a fixed element differs from the valuation multiple
of the uniformizer character by a multiple of the degree.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.Marked.Brauer
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp



open Arith.LocalCoh
open Selmer.Reciprocity Selmer.Bar
variable {p q : Nat.Primes}
local notation "G" => GQp q
local notation "U" => (Qpbar q)ˣ
local notation "k" => ZMod p

def ord (q : Nat.Primes) (a : (Qpbar q)ˣ) : ℤ :=
  if h : ∃ n : ℤ, ‖a.val‖ = ‖(q.val : Qpbar q)‖ ^ n then h.choose else 0

theorem ord_norm {a : U} (h : ∀ g ∈ North.inertia q, action q g a = a) :
    ‖a.val‖ = ‖(q.val : Qpbar q)‖ ^ ord q a := by
  have hn := North.unram_zpow (p := q) a.ne_zero
    (fun g hg => congrArg Units.val (h g hg))
  erw [ord,dite_eq_left hn]
  exact hn.choose_spec

theorem ord_of_norm {a : U} (n : ℤ) (h : ‖a.val‖ = ‖(q.val : Qpbar q)‖ ^ n) :
    ord q a = n := by
  have hn : ∃ m : ℤ, ‖a.val‖ = ‖(q.val : Qpbar q)‖ ^ m := ⟨n,h⟩
  rw [ord,dite_eq_left hn]
  exact zpow_right_injective₀ (North.norm_p_pos q) (North.norm_p_lt_one q).ne
    (hn.choose_spec.symm.trans h)

theorem proportional {d : G → k} (lc : IsLocallyConstant d)
    (add : ∀ g h, d (g*h) = d g + d h)
    (inert : ∀ g ∈ North.inertia q, d g = 0) (g : G) :
    d g = d (North.frob q) * (reading p q).ψ g := by
  let y := (reading p q).ψ
  let f : G := North.frob q
  have ylc : IsLocallyConstant y := (IsLocallyConstant.iff_eventually_eq _).mpr
    (reading_lc p q)
  obtain ⟨n,u,hu,h⟩ := Curve.north_generates q g _
    ((lc.eventually_eq g).and (ylc.eventually_eq g))
  let j : G := u
  have h₁ : d (f ^ n * j) = d g := h.1
  have h₂ : y (f ^ n * j) = y g := h.2
  have hm (x z : G) : y (x*z) = y x + y z := (reading p q).add x z
  have ha : y f = 1 := reading_unit p q
  have hi (x : G) (hx : x ∈ North.inertia q) : y x = 0 := reading_inert p q x hx
  have hp (m : ℕ) : d (f ^ m) = d f * y (f ^ m) := by
    induction m with
    | zero => erw [pow_zero,inert 1 (Subgroup.one_mem _),hi 1 (Subgroup.one_mem _),mul_zero]
    | succ m ih => erw [pow_succ,add,hm,ih,ha,mul_add,mul_one]
  change d g = d f * y g
  erw [← h₁,← h₂,add,hm,hp,inert j hu,hi j hu,add_zero,add_zero]

private theorem close_root (hpq : p.val ∣ q.val - 1)
    {x : North.QL q} (unit : ‖x‖ = 1) {g : North.GLoc q} (hg : g ∈ North.inertia q)
    (ht : (g x/x)^p.val = 1) : g x / x = 1 := by
  have hu : ‖g x‖ = 1 := (North.norm_gloc g x).trans unit
  have hv : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv,unit,inv_one]
  apply North.root_small_one q ht (NorthBridge.Mark.away hpq)
  rw [div_eq_mul_inv,North.small_mul q hu.le hv,North.small_inv,
    North.small_inertia q hg,mul_inv_cancel₀ ((North.small_ne_zero q).mpr unit)]

theorem unit_fixed (hpq : p.val ∣ q.val - 1) {x : U} (unit : ‖x.val‖ = 1)
    (hx : ∀ g, action q g (x ^ p.val) = x ^ p.val) {g : G} (hg : g ∈ North.inertia q) :
    action q g x = x := by
  have ht : (action q g x / x)^p.val = 1 := by
    rw [div_pow,← map_pow,hx,div_self']
  apply div_eq_one.mp
  apply Units.ext
  rw [Units.val_div_eq_div_val,action_val]
  have hh := congrArg Units.val ht
  rw [Units.val_pow_eq_pow_val,Units.val_div_eq_div_val,action_val] at hh
  exact close_root hpq unit hg hh

variable (hpq : p.val ∣ q.val - 1) (i : qbar →+* Qpbar q)

include hpq in
lemma mu_fixed (a : k) (g : G) : action q g (μ p i a) = μ p i a := by
  have e : ((Curve.atPrime p q).w g).val = 1 := by
    erw [← Curve.scalar_at p q g]
    change (North.cycl₁ p (North.loc q g)).val = 1
    rw [trivial_cycl hpq]
    rfl
  refine ((Curve.atPrime p q).act_root g (scale p i * a)).trans ?_
  change Base.root q p (((Curve.atPrime p q).w g).val * _) = Base.root q p _
  rw [e,one_mul]
  rfl

include hpq in
theorem unit_character {x : U} (unit : ‖x.val‖ = 1)
    (hx : ∀ g, action q g (x ^ p.val) = x ^ p.val) :
    ∃ t : k, ∀ g, μ p i (t * (reading p q).ψ g) = action q g x / x := by
  have ht (g : G) : (action q g x / x)^p.val = 1 := by
    rw [div_pow,← map_pow,hx,div_self']
  choose d hd using fun g => mu_exists p i _ (ht g)
  have lc : IsLocallyConstant d := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [(action_lc x).eventually_eq g] with u hu
    apply mu_injective p i
    rw [hd,hd]
    exact congrArg (· / x) hu
  have add (g h : G) : d (g*h) = d g + d h := by
    apply mu_injective p i
    rw [show μ p i (d g+d h) = μ p i (d g) * μ p i (d h) from by
      rw [μ,μ,μ,mul_add,AddChar.map_add_eq_mul],← mu_fixed hpq i (d h) g,
      hd,hd,hd,map_div,mul_comm,div_mul_div_cancel,map_mul]
    rfl
  have hi (g : G) (hg : g ∈ North.inertia q) : d g = 0 := by
    apply mu_injective p i
    rw [hd,unit_fixed hpq unit hx hg,div_self',μ,mul_zero,AddChar.map_zero_eq_one]
  exact ⟨d (North.frob q),fun g => (congrArg (μ p i) (proportional lc add hi g).symm).trans
    (hd g)⟩

variable (e : Embeddings)

def uniformRoot (p q : Nat.Primes) : (Qpbar q)ˣ :=
  Units.mk0 (e q (CFT.Kummer.root p.val (primeUnit q)))
    ((map_ne_zero _).mpr (CFT.Kummer.root_ne _))

lemma uniformRoot_power (p q : Nat.Primes) :
    ((uniformRoot e p q)^p.val).val = (q.val : Qpbar q) := by
  rw [Units.val_pow_eq_pow_val]
  change e q (CFT.Kummer.root p.val (primeUnit q)) ^ p.val = _
  rw [← map_pow,root_prime,map_natCast]

lemma uniformRoot_fixed (p q : Nat.Primes) (g : GQp q) :
    action q g ((uniformRoot e p q)^p.val) = (uniformRoot e p q)^p.val := by
  apply Units.ext
  rw [action_val,uniformRoot_power,map_natCast]

lemma uniformRoot_ratio (p q : Nat.Primes) (g : GQp q) :
    μ p (e q) (-kummer e p q g) = action q g (uniformRoot e p q) / uniformRoot e p q := by
  apply Units.ext
  rw [mu_val,neg_neg,kummer,Kummer.char_eq,CFT.Kummer.value,map_div₀,Units.val_div_eq_div_val,
    action_val]
  exact congrArg (· / e q (CFT.Kummer.root p.val (primeUnit q)))
    (resQ_apply (e q) g (CFT.Kummer.root p.val (primeUnit q)))

lemma mu_linear (a b : k) (m : ℤ) :
    μ p i ((m : k) * a + b) = μ p i a ^ m * μ p i b := by
  rw [μ,μ,μ,mul_add,mul_left_comm _ (m : k),AddChar.map_add_eq_mul,
    ← AddChar.map_zsmul_eq_zpow,zsmul_eq_mul]

include hpq in
theorem decompose (x : U) (hx : ∀ g, action q g (x ^ p.val) = x ^ p.val) :
    ∃ t : k, ∀ g, μ p (e q)
      ((ord q (x ^ p.val) : k) * (-kummer e p q g) + t * (reading p q).ψ g) =
      action q g x / x := by
  let y := uniformRoot e p q
  let m := ord q (x ^ p.val)
  let z := x / y ^ m
  have he : z ^ p.val = x ^ p.val / (y^p.val) ^ m := by
    rw [show z = x / y ^ m from rfl,div_pow]
    exact congrArg (x ^ p.val / ·) (map_zpow (powMonoidHom p.val) y m)
  have hz : ‖z.val‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one p.property.ne_zero).mp
    have hx' : ‖(x ^ p.val).val‖ = ‖(q.val : Qpbar q)‖ ^ m :=
      ord_norm fun g _ => hx g
    have hy : (y ^ p.val).val = (q.val : Qpbar q) := uniformRoot_power e p q
    rw [← norm_pow,← Units.val_pow_eq_pow_val,he,Units.val_div_eq_div_val,norm_div,
      Units.val_zpow_eq_zpow_val,norm_zpow,hx',hy,one_pow]
    exact div_self (zpow_ne_zero m (North.norm_p_pos q).ne')
  have hf (g : G) : action q g (z ^ p.val) = z ^ p.val := by
    rw [he,map_div,map_zpow,hx,show action q g (y^p.val) = _ from uniformRoot_fixed e p q g]
  obtain ⟨t,ht⟩ := unit_character hpq (e q) hz hf
  refine ⟨t,fun g => ?_⟩
  rw [mu_linear,uniformRoot_ratio,ht]
  change (action q g y / y)^m * (action q g (x / y^m) / (x / y^m)) = _
  rw [map_div,map_zpow,div_div_div_comm,div_zpow,mul_div_cancel]

end ECPoints.Global.Prime.Excision.Marked.Brauer

#print axioms ECPoints.Global.Prime.Excision.Marked.Brauer.ord_norm
#print axioms ECPoints.Global.Prime.Excision.Marked.Brauer.proportional
#print axioms ECPoints.Global.Prime.Excision.Marked.Brauer.decompose
