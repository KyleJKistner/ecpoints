import Bridge.CyclicExact
import Selmer.RootSurjection

/-!
# Local roots for the mixed trace

Use the compatible roots already fixed by openai/math. The fixed-field
separation condition follows from infinite Galois correspondence for
an open local subgroup. The same formulas apply at q = p.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

namespace ECPoints.Global.Roots
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Function Filter Selmer Selmer.Primitive Selmer.ArithInv Topology

variable {ℓ : ℕ} [Fact ℓ.Prime] {G : Type} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (j : G →* GQp ℓ)

def action : G →* (Qpbar ℓ ≃+* Qpbar ℓ) :=
  MonoidHom.mk' (fun g => (j g).toRingEquiv) (by
    intro g h
    rw [map_mul]
    rfl)

open IntermediateField

theorem separate (inj : Injective j) (op : IsOpenMap j) (U : Subgroup G)
    (hU : (U : Set G) ∈ 𝓝 1) (g h : G)
    (eq : ∀ x, (∀ t ∈ U, action j t x = x) → action j g x = action j h x) :
    g⁻¹ * h ∈ U := by
  let V := U.map j
  have ho : IsOpen (V : Set (GQp ℓ)) := op _ (U.isOpen_of_mem_nhds hU)
  have hv : (fixedField V).fixingSubgroup = V :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨V,V.isClosed_of_isOpen ho⟩
  have mem : j (g⁻¹*h) ∈ V := by
    rw [← hv,IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have he := eq x (fun t ht => (IntermediateField.mem_fixedField_iff V x).mp hx (j t) ⟨t,ht,rfl⟩)
    change j g x = j h x at he
    rw [map_mul,map_inv]
    change (j g).symm (j h x) = x
    rw [← he,AlgEquiv.symm_apply_apply]
  obtain ⟨u,hu,e⟩ := mem
  exact inj e ▸ hu

omit [IsTopologicalGroup G] in
theorem orbit (cj : Continuous j) (x : Qpbar ℓ) : LC₁ (𝓝) (fun g => action j g x) :=
  fun g => (cj.tendsto g).eventually
    (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[ℓ]) x) (j g))

variable (ι : qbar →+* Qpbar ℓ) {n p b : ℕ} [NeZero n] [Fact p.Prime] [NeZero b]

theorem all_roots {y : Qpbar ℓ} (hy : y ^ n = 1) : ∃ x : ZMod n, ι (tateChar n x) = y := by
  obtain ⟨i,_,hi⟩ := ((isPrimitiveRoot_tateRoot n).map_of_injective ι.injective)
    |>.eq_pow_of_pow_eq_one hy
  exact ⟨i,by simpa only [tateChar_natCast,map_pow] using hi⟩

omit [NeZero b] in
theorem compatibility (θ : ZMod n →+* ZMod p) (hn : n = b*p) (x : ZMod n) :
    ι (tateChar n x) ^ b = ι (tateChar p (θ x)) := by
  have h : p ∣ n := ⟨b,hn.trans (mul_comm _ _)⟩
  have eq : θ x = x.cast := by
    conv => lhs; rw [← ZMod.natCast_zmod_val x,map_natCast]
    exact ZMod.natCast_val x
  have e : n / p = b := by rw [hn,Nat.mul_div_cancel _ (NeZero.pos _)]
  rw [← map_pow,← e,tateChar_pow_div h,eq]

variable (θ : ZMod n →+* ZMod p) (ω : G →* ZMod n) (χ : G →* ZMod p)

def package (inj : Injective j) (op : IsOpenMap j) (cj : Continuous j) (hn : n = b*p)
    (hw : ∀ g, ω g = (modCyc n (resQ ι (j g))).val)
    (hc : ∀ g, χ g = (modCyc p (resQ ι (j g))).val) :
    LocalRoots θ ω χ (𝓝) p b where
  F := Qpbar ℓ
  A := action j
  separate := fun U _ _ hU => separate j inj op U hU
  roots := {
    orbit := orbit j cj
    small := fun x => ι (tateChar p x)
    high := fun x => ι (tateChar n x)
    nonzero := fun _ => (map_ne_zero _).mpr (tateChar_ne_zero _)
    inj := ι.injective.comp (injective_tateChar p)
    inj' := ι.injective.comp (injective_tateChar n)
    add := fun x y => by rw [AddChar.map_add_eq_mul,map_mul]
    add' := fun x y => by rw [AddChar.map_add_eq_mul,map_mul]
    equiv := fun g x => by rw [hc,← gal_tateChar,resQ_apply]; rfl
    equiv' := fun g x => by rw [hw,← gal_tateChar,resQ_apply]; rfl
    killed := fun x => by rw [← map_pow,tateChar_pow,map_one]
    all := fun y hy => all_roots ι (by rw [hn]; exact hy)
    compat := compatibility ι θ hn
    divide := by
      intro y hy
      obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq y (NeZero.pos b)
      exact ⟨x,fun e => hy (hx.symm.trans (by rw [e,zero_pow (NeZero.ne b)])),hx⟩ }

/-- Any residue map between these two rings acts as ordinary reduction. -/
theorem reduction (x : ZMod n) : θ x = x.cast := by
  conv => lhs; rw [← ZMod.natCast_zmod_val x,map_natCast]
  exact ZMod.natCast_val x

theorem reduced_character (hn : p ∣ n) (σ : GQ) :
    θ (modCyc n σ).val = (modCyc p σ).val :=
  (reduction θ _).trans (cast_modCyc hn σ)

end ECPoints.Global.Roots

#print axioms ECPoints.Global.Roots.package
