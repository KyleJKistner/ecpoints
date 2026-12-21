import Bridge.EulerReadings

/-!
# The local Euler defect for one-dimensional coefficients away from p

Let N be the intersection of the two character kernels. Restrict the
constant and cyclotomic characters to N at the level of cohomology.
For a nontrivial cyclotomic action the two distinct eigenspaces fill
the two-dimensional space of additive characters. When the cyclotomic
action is trivial the whole space is fixed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace ECPoints.Local.Euler
open OAI.NumberTheory.Transcendence Arith Arith.LocalCoh Modularity.Def Modularity.Def.LocalEP
open Representation Function Module
open scoped Classical

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {G : Type} [Group G] [TopologicalSpace G] {N : Subgroup G}
  (b : FieldBase p q G) {α β : Representation (ZMod p) G (ZMod p)}
local notation "k" => ZMod p
local notation "𝟙" => trivR k G
local notation "X" => Z (trivR k N)

omit [TopologicalSpace G] in
theorem scale (α : Representation k G k) (g : G) (x : k) :
    α g x = α g 1 * x := by
  simpa [mul_comm] using (α g).map_smul x (1 : k)

def char (α : Representation k G k) : G →* kˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g => α g 1
      map_one' := by simp
      map_mul' := fun g h => by rw [map_mul,Module.End.mul_apply,scale α g] }

omit [TopologicalSpace G] in
theorem one_iff (α : Representation k G k) (g : G) :
    char α g = 1 ↔ α g = 1 := by
  rw [← Units.val_inj]
  change α g 1 = 1 ↔ _
  refine ⟨fun h => LinearMap.ext fun x => ?_,fun h => by rw [h]; rfl⟩
  rw [scale,h,one_mul]
  rfl

omit [TopologicalSpace G] in
theorem index (α β : Representation k G k) : ¬ p ∣ (α.ker ⊓ β.ker).index := by
  let f := (char α).prod (char β)
  have e : α.ker ⊓ β.ker = f.ker := by
    ext x
    simp only [f,Subgroup.mem_inf,MonoidHom.mem_ker,MonoidHom.prod_apply,Prod.ext_iff,
      Prod.fst_one,Prod.snd_one,one_iff]
  rw [e,Subgroup.index_ker]
  intro h
  have t := h.trans f.range.card_subgroup_dvd_card
  rw [Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card_units] at t
  have hp : p.Prime := Fact.out
  have ne : ¬ p ∣ p-1 := Nat.not_dvd_of_pos_of_lt (by have := hp.two_le; omega)
    (Nat.sub_lt hp.pos Nat.one_pos)
  exact ((hp.dvd_mul.mp t).elim ne ne)

omit [TopologicalSpace G] in
theorem distinguish (h : α ≠ β) : ∃ g, α g 1 ≠ β g 1 := by
  by_contra! e
  exact h (MonoidHom.ext fun g => LinearMap.ext fun x => by rw [scale α,scale β,e])

omit [TopologicalSpace G] in
theorem no_class_fixed (ha : α ≠ 𝟙) (x : k) (hx : ∀ g, α g x = x) : x = 0 := by
  obtain ⟨g,hg⟩ := distinguish ha
  have e := hx g
  rw [scale] at e
  exact (mul_eq_zero.mp (show (α g 1 - 1) * x = 0 by rw [sub_mul,e,one_mul,sub_self])).resolve_left
    (sub_ne_zero.mpr hg)

def pullTo (t : N ≤ α.ker) : Z α →ₗ[k] X where
  toFun z := read N t z LinearMap.id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem constant_inj (hi : ¬ p ∣ N.index) (t : N ≤ (𝟙).ker) :
    Function.Injective (pullTo t) := by
  refine (injective_iff_map_eq_zero _).mpr fun z h => ?_
  obtain ⟨v,hv⟩ := Probe.average_module (𝟙) z.val
    (fun g l => (z.2.2 g l).trans (add_comm ..)) N hi 0 (fun g hg => by
      rw [map_zero,sub_zero]
      exact congrFun (congrArg Subtype.val h) ⟨g,hg⟩)
  exact Subtype.ext (funext fun g => (hv g).trans (sub_self v))

theorem pull_kernel (lc : IsLocallyConstant α) (hi : ¬ p ∣ N.index)
    (t : N ≤ α.ker) :
    LinearMap.ker (pullTo t) = LinearMap.range (delta lc) := by
  ext z
  constructor
  · intro h
    obtain ⟨v,hv⟩ := Probe.average_module α z.val
      (fun g l => (z.2.2 g l).trans (add_comm ..)) N hi 0 (fun g hg => by
        rw [map_zero,sub_zero]
        exact congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp h)) ⟨g,hg⟩)
    exact ⟨v,Subtype.ext (funext fun g => (hv g).symm)⟩
  · rintro ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    refine Subtype.ext (funext fun n => ?_)
    change α n.val v - v = 0
    rw [MonoidHom.mem_ker.mp (t n.property)]
    exact sub_self v

variable [N.Normal]

theorem eigen {x : X} {t : N ≤ α.ker} (hx : x ∈ LinearMap.range (pullTo t))
    (g : G) (n : N) :
    x.val (conjugate g n) = α g 1 * x.val n := by
  obtain ⟨z,rfl⟩ := hx
  exact (crossed t z g n).trans (scale α g _)

theorem separate (h : α ≠ β) (t : N ≤ α.ker) (u : N ≤ β.ker) :
    LinearMap.range (pullTo t) ⊓ LinearMap.range (pullTo u) = ⊥ := by
  obtain ⟨g,hg⟩ := distinguish h
  refine eq_bot_iff.mpr fun x hx => ?_
  change x = 0
  refine Subtype.ext (funext fun n => ?_)
  have e := (eigen hx.1 g n).symm.trans (eigen hx.2 g n)
  exact (mul_eq_zero.mp (show (α g 1 - β g 1) * x.val n = 0 by
    rw [sub_mul,e,sub_self])).resolve_left (sub_ne_zero.mpr hg)

variable {γ : Representation (ZMod p) G (ZMod p)}

theorem third (hab : α ≠ β) (hac : α ≠ γ) (hbc : β ≠ γ)
    (t : N ≤ α.ker) (u : N ≤ β.ker) (v : N ≤ γ.ker)
    (full : LinearMap.range (pullTo u) ⊔ LinearMap.range (pullTo v) = ⊤) :
    LinearMap.range (pullTo t) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp (full.symm ▸ (Submodule.mem_top (x := x)))
  subst x
  have rel (g : G) : (α g 1 - β g 1) • y = (γ g 1 - α g 1) • z := by
    refine Subtype.ext (funext fun n => ?_)
    have h := eigen hx g n
    simp only [Submodule.coe_add,Pi.add_apply,eigen hy,eigen hz] at h
    change (α g 1 - β g 1) * y.val n = (γ g 1 - α g 1) * z.val n
    linear_combination -h
  have kill (g : G) : (α g 1 - β g 1) • y = 0 := by
    change (α g 1 - β g 1) • y ∈ (⊥ : Submodule k X)
    rw [← separate hbc u v]
    exact ⟨Submodule.smul_mem _ _ hy,by rw [rel]; exact Submodule.smul_mem _ _ hz⟩
  obtain ⟨g,hg⟩ := distinguish hab
  obtain ⟨l,hl⟩ := distinguish hac
  have fy := (smul_eq_zero.mp (kill g)).resolve_left (sub_ne_zero.mpr hg)
  have fz := (smul_eq_zero.mp ((rel l).symm.trans (kill l))).resolve_left
    (sub_ne_zero.mpr (Ne.symm hl))
  rw [fy,fz,zero_add]
  exact Submodule.zero_mem _

variable [IsTopologicalGroup G]

omit [N.Normal] in
include b in
theorem pull_rank (lc : IsLocallyConstant α) (ha : α ≠ 𝟙) (hi : ¬ p ∣ N.index)
    (t : N ≤ α.ker) :
    finrank k (LinearMap.range (pullTo t)) + 1 = finrank k (Z α) := by
  have := Top.finiteZ b lc
  have e := (pullTo t).finrank_range_add_finrank_ker
  rwa [pull_kernel lc hi,LinearMap.finrank_range_of_inj (delta_inj lc (no_class_fixed ha)),
    Module.finrank_self] at e

theorem basis (ne : p ≠ q) (op : IsOpen (N : Set G)) (hi : ¬ p ∣ N.index)
    (t : N ≤ (𝟙).ker) (u : N ≤ b.T.ker) :
    finrank k (Z (𝟙)) = (if b.T = 𝟙 then 2 else 1) ∧
    LinearMap.range (pullTo t) ⊔ LinearMap.range (pullTo u) = ⊤ := by
  classical
  have hc : IsLocallyConstant (𝟙) := .const _
  have ht := Top.finiteZ b hc
  have hw := finite_char b op u
  have d := dim_char b op ne u
  have e : finrank k (Z b.T) = 2 := by rw [b.dim_Z]; simp [FieldBase.deg,ne]
  have r := LinearMap.finrank_range_of_inj (constant_inj hi t)
  split_ifs with h
  · rw [h] at e
    have top : LinearMap.range (pullTo t) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [r,e,d])
    exact ⟨e,by rw [top,top_sup_eq]⟩
  · have sep := separate (Ne.symm h) t u
    have dim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (pullTo t))
      (LinearMap.range (pullTo u))
    have le := (LinearMap.range (pullTo t) ⊔ LinearMap.range (pullTo u)).finrank_le
    have dr := pull_rank b b.lc_T h hi u
    have := Top.add_char b
    have pos : 0 < finrank k (Z (𝟙)) := Module.finrank_pos
    rw [sep,finrank_bot,r] at dim
    exact ⟨by omega,Submodule.eq_top_of_finrank_eq (by omega)⟩

theorem line_zero (ne : p ≠ q) (lc : IsLocallyConstant α) :
    D b.deg α = 0 := by
  by_cases same : α = b.T
  · rw [same,Top.D_T]
  let N := α.ker ⊓ b.T.ker
  have op : IsOpen (N : Set G) := (op_ker lc).inter (op_ker b.lc_T)
  have hi : ¬ p ∣ N.index := index α b.T
  have t : N ≤ (𝟙).ker := fun _ _ => rfl
  have u : N ≤ b.T.ker := inf_le_right
  have a : N ≤ α.ker := inf_le_left
  have h : finrank k (Z α) = 1 := by
    obtain ⟨d,f⟩ := basis b ne op hi t u
    by_cases ht : α = 𝟙
    · rw [ht,d,ite_eq_right (fun e => same (ht.trans e.symm))]
    have c := pull_rank b lc ht hi a
    by_cases hw : 𝟙 = b.T
    · have hEq : LinearMap.range (pullTo t) = ⊤ := by
        have rank := LinearMap.finrank_range_of_inj (constant_inj hi t)
        have := finite_char b op u
        exact Submodule.eq_top_of_finrank_eq (by rw [rank,d,ite_eq_left hw.symm,dim_char b op ne u])
      have sp := separate ht a t
      rw [hEq,inf_top_eq] at sp
      rwa [sp,finrank_bot,zero_add,eq_comm] at c
    have z := third ht same hw a t u f
    rwa [z,finrank_bot,zero_add,eq_comm] at c
  rw [D,Top.top_dim b SESUpgrade.assemblyStep lc,hom_line_zero same,h,Module.finrank_self]
  simp [FieldBase.deg,ne]

end ECPoints.Local.Euler
#print axioms ECPoints.Local.Euler.basis
#print axioms ECPoints.Local.Euler.line_zero
