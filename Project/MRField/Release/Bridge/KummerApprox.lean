import MRField.Release.Bridge.KummerMatch
import OAI.NumberTheory.Transcendence.Arith.Place.Approx
import OAI.NumberTheory.Transcendence.Arith.Place.Log

/-!
# Weak approximation modulo powers at a finite set of finite places

We impose no restrictions away from the indicated places. In particular,
an auxiliary character constructed this way may ramify elsewhere.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4300
namespace ECPoints.Global.Kummer
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CFT.Kummer
open Selmer.Primitive Selmer.Bar Filter Topology

section Approximation
variable {F : Type} [Field F] [NumberField F]

theorem approx_units {S : Set (FinPlace F)} (hs : S.Finite)
    (U : ∀ v : S, Set (Place.fin v.val).Completionˣ)
    (ho : ∀ v, IsOpen (U v)) (hne : ∀ v, (U v).Nonempty) :
    ∃ a : Fˣ, ∀ v : S, (Place.fin v.val).algebraUnits a ∈ U v := by
  classical
  by_cases he : Nonempty S
  · let w (v : S) := Place.fin v.val
    have hw : Function.Injective w := fun _ _ h => Subtype.ext (Place.fin.inj h)
    let V (v : S) := Units.val '' U v
    have hf := hs.to_subtype
    have op : IsOpen (Set.univ.pi V) :=
      isOpen_set_pi Set.finite_univ (fun v _ => Units.isOpenMap_val _ (ho v))
    have h : (Set.univ.pi V).Nonempty := by
      choose u hu using hne
      exact ⟨fun v => (u v).val,fun v _ => ⟨u v,hu v,rfl⟩⟩
    obtain ⟨a,ha⟩ := (Place.denseRange_algebraMap_pi hw).exists_mem_open op h
    have ha' (v : S) : ∃ x ∈ U v, x.val = algebraMap F (w v).Completion a :=
      ha v (Set.mem_univ v)
    have ne : a ≠ 0 := by
      obtain ⟨v⟩ := he
      obtain ⟨x,_,hx⟩ := ha' v
      exact fun h => x.ne_zero (by rw [hx,h,map_zero])
    refine ⟨Units.mk0 a ne,fun v => ?_⟩
    obtain ⟨x,hx,heq⟩ := ha' v
    exact (show x = (Place.fin v.val).algebraUnits (Units.mk0 a ne) from Units.ext heq) ▸ hx
  · exact ⟨1, fun v => (he ⟨v⟩).elim⟩

theorem approx_pow {S : Set (FinPlace F)} (hs : S.Finite)
    {n : ℕ} [NeZero n] (u : ∀ v : S, (Place.fin v.val).Completionˣ) :
    ∃ a : Fˣ, ∀ v : S, ∃ x : (Place.fin v.val).Completionˣ,
      x ^ n = (Place.fin v.val).algebraUnits a / u v := by
  let U (v : S) := {t : (Place.fin v.val).Completionˣ | ∃ x, x ^ n = t / u v}
  have op (v : S) : IsOpen (U v) :=
    (v.val.isOpen_pow_range (NeZero.ne n)).preimage (continuous_id'.div_const (u v))
  exact approx_units hs U op (fun v => ⟨u v,1,by rw [one_pow,div_self']⟩)

end Approximation

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [NeZero p]
  {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)

theorem match_value (fix : ∀ g, tateLine K p g = 1)
    {b : localGal K ι → ZMod p} (hb : LC₁ (𝓝) b)
    (d : s1 ((tateLine K p).comp (resK K ι)) b = 0) :
    ∃ u : (Place.fin (finPlace K ι)).Completionˣ,
      ∀ a : Kˣ, ∀ v : (Place.fin (finPlace K ι)).Completionˣ,
        v ^ p = (Place.fin (finPlace K ι)).algebraUnits a / u →
        ∀ g : localGal K ι, cocycle p a (resK K ι g) = b g := by
  obtain ⟨x,hx,eq⟩ := local_witness ι hb d
  obtain ⟨u,hu⟩ := (completionEquiv K ι).surjective ⟨x.val ^ p,hx⟩
  have h : localMap K ι u = x.val ^ p := congrArg Subtype.val hu
  have ne : u ≠ 0 := fun e => (pow_ne_zero p x.ne_zero) (by
    rw [← h,e]
    exact map_zero (localMap K ι))
  refine ⟨Units.mk0 u ne,fun a v hv g => injective_tateChar p (ι.injective ?_)⟩
  have hz : g.val (ι (tateRoot p)) = ι (tateRoot p) := by
    have he : (modCyc p (resQ ι g)).val = 1 := fix (resK K ι g)
    rw [← resQ_apply,gal_tateRoot,he,tateChar_one]
  let w := localMap K ι v
  have nw : w ≠ 0 := (map_ne_zero _).mpr v.ne_zero
  have hw : g.val w = w := fix_localMap ι _ g.property
  have hp : ι (root p a) ^ p = (w * x.val) ^ p := by
    rw [← map_pow,root_pow,mul_pow,← localMap_algebra]
    have ht := congrArg Units.val (div_eq_iff_eq_mul.mp hv.symm)
    rw [Place.coe_algebraUnits,Units.val_mul,Units.val_pow_eq_pow_val] at ht
    unfold w
    rw [← map_pow,ht,map_mul]
    exact congrArg (localMap K ι (v.val ^ p) * ·) h
  rw [char_local,eq]
  refine (ratio_eq ((isPrimitiveRoot_tateRoot p).map_of_injective ι.injective)
    g.val.toRingHom hz (mul_ne_zero nw x.ne_zero) hp).trans ?_
  change g.val (w * x.val) / (w * x.val) = _
  rw [map_mul,hw,mul_div_mul_left _ _ nw]

theorem point_value (fix : ∀ g, tateLine K p g = 1)
    (v : FinPlace K) (b : localGal K (pointAt v) →* Multiplicative (ZMod p))
    (hb : LC₁ (𝓝) b) :
    ∃ u : (Place.fin v).Completionˣ, ∀ a : Kˣ,
      (∃ x, x ^ p = (Place.fin v).algebraUnits a / u) →
      ∀ g : localGal K (pointAt v), cocycle p a (resK K (pointAt v) g) = (b g).toAdd := by
  let c := fun g => (b g).toAdd
  have hc : LC₁ (𝓝) c := fun g => (hb g).mono fun _ h => congrArg Multiplicative.toAdd h
  have d : s1 ((tateLine K p).comp (resK K (pointAt v))) c = 0 := by
    funext g h
    simp only [s1,MonoidHom.comp_apply,fix,one_mul,c,map_mul,Pi.zero_apply]
    change c h - (c g + c h) + c g = 0
    abel
  have aux (w : FinPlace K) (hw : finPlace K (pointAt v) = w) :
      ∃ u : (Place.fin w).Completionˣ, ∀ a : Kˣ,
        (∃ x, x ^ p = (Place.fin w).algebraUnits a / u) →
        ∀ g, cocycle p a (resK K (pointAt v) g) = c g := by
    subst w
    obtain ⟨u,hu⟩ := match_value (pointAt v) fix hc d
    exact ⟨u,fun a he => he.elim fun x hx => hu a x hx⟩
  exact aux _ (finPlace_pointAt v)

def character (fix : ∀ g, tateLine K p g = 1) (a : Kˣ) :
    GK K →* Multiplicative (ZMod p) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (cocycle p a g)) (by
    intro g h
    have he := congrFun (congrFun (closed p a) g) h
    simp only [s1,fix,one_mul,Pi.zero_apply] at he
    rw [sub_add_eq_add_sub,sub_eq_zero,add_comm] at he
    exact congrArg Multiplicative.ofAdd he.symm)

theorem prescribe (fix : ∀ g, tateLine K p g = 1)
    {S : Set (FinPlace K)} (hs : S.Finite)
    (b : ∀ v : S, localGal K (pointAt v.val) →* Multiplicative (ZMod p))
    (hb : ∀ v, LC₁ (𝓝) (b v)) :
    ∃ y : GK K →* Multiplicative (ZMod p), LC₁ (𝓝) y ∧
      ∀ (v : S) (g : localGal K (pointAt v.val)),
        y (resK K (pointAt v.val) g) = b v g := by
  choose u hu using fun v : S => point_value fix v.val (b v) (hb v)
  obtain ⟨a,ha⟩ := approx_pow (n := p) hs u
  exact ⟨character fix a,fun g => (lc p a g).mono fun _ h => congrArg Multiplicative.ofAdd h,
    fun v g => Multiplicative.toAdd.injective (hu v a (ha v) g)⟩

end ECPoints.Global.Kummer

#print axioms ECPoints.Global.Kummer.prescribe
