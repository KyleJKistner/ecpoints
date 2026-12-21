import Bridge.TwoDual
import Bridge.Probe
import Mathlib.RepresentationTheory.Irreducible

/-!
# Reading a vector-valued cocycle on a subgroup

For p unequal to the local prime q, the scalar additive characters of
an open kernel fixing the p-th roots of unity have dimension two. One
of these characters is nonzero and invariant under conjugation.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace ECPoints.Local.Euler
open OAI.NumberTheory.Transcendence Arith Arith.LocalCoh Modularity.Def Modularity.Def.LocalEP
open Representation Function Module

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {G : Type} [Group G] [TopologicalSpace G] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  (b : FieldBase p q G) {μ : Representation (ZMod p) G V}
  (N : Subgroup G) (op : IsOpen (N : Set G))
local notation "k" => ZMod p

def read (tr : N ≤ μ.ker) (z : Z μ) :
    Module.Dual k V →ₗ[k] Z (trivR k N) where
  toFun f := ⟨fun n => f (z.val n),
    (z.2.1.comp_continuous continuous_subtype_val).comp f, by
      intro g h
      change f (z.val (g.val*h.val)) = f (z.val h) + f (z.val g)
      rw [z.2.2,map_add,MonoidHom.mem_ker.mp (tr g.property)]
      rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {N} [N.Normal]

def conjugate (g : G) (n : N) : N :=
  ⟨g*n.val*g⁻¹,Subgroup.Normal.conj_mem (inferInstance : N.Normal) _ n.property _⟩

theorem crossed (tr : N ≤ μ.ker) (z : Z μ) (g : G) (n : N) :
    z.val (conjugate g n) = μ g (z.val n) := by
  have h : (conjugate g n).val * g = g * n.val := by simp [conjugate]
  have e := congrArg z.val h
  rw [z.2.2,z.2.2,MonoidHom.mem_ker.mp (tr (conjugate g n).property)] at e
  change z.val g + _ = _ at e
  rw [add_comm (z.val g)] at e
  exact add_right_cancel e

omit [N.Normal] in
theorem trivial_sub (h : N ≤ b.T.ker) : (b.sub N op).T = trivR k N := by
  apply MonoidHom.ext
  intro n
  exact MonoidHom.mem_ker.mp (h n.property)

variable [IsTopologicalGroup G]

include op in
omit [N.Normal] in
theorem dim_char (ne : p ≠ q) (h : N ≤ b.T.ker) :
    finrank k (Z (trivR k N)) = 2 := by
  rw [← trivial_sub b op h,(b.sub N op).dim_Z]
  simp [FieldBase.deg,ne]

include op in
omit [N.Normal] in
theorem finite_char (h : N ≤ b.T.ker) : Finite (Z (trivR k N)) := by
  rw [← trivial_sub b op h]
  infer_instance

include b op in
omit [IsTopologicalGroup G] in
theorem invariant_char :
    ∃ y : Z (trivR k N), y ≠ 0 ∧ ∀ g : G, ∀ n : N, y.val (conjugate g n) = y.val n := by
  obtain ⟨y,hy,h⟩ := Top.degree_char (b.sub N op)
  refine ⟨y,hy,fun g n => h _ _ ?_⟩
  change Arith.Local.absDegree q (b.σ (g*n.val*g⁻¹)) = Arith.Local.absDegree q (b.σ n.val)
  rw [map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,mul_comm _ (Arith.Local.absDegree q (b.σ n.val))]
  simp

variable [Finite V]

omit [IsTopologicalGroup G] [Finite V] in
theorem spans (hi : μ.IsIrreducible) (tr : N ≤ μ.ker) (z : Z μ)
    (nz : ∃ n : N, z.val n ≠ 0) :
    Submodule.span k (Set.range fun n : N => z.val n) = ⊤ := by
  let U := Submodule.span k (Set.range fun n : N => z.val n)
  let S : Subrepresentation μ := {
    toSubmodule := U
    apply_mem_toSubmodule := by
      intro g
      refine (Submodule.span_le.mpr ?_ : U ≤ U.comap (μ g))
      rintro _ ⟨n,rfl⟩
      exact Submodule.subset_span ⟨conjugate g n,crossed tr z g n⟩ }
  rcases hi.eq_bot_or_eq_top S with h|h
  · obtain ⟨n,hn⟩ := nz
    have h₀ : U = ⊥ := congrArg Subrepresentation.toSubmodule h
    have h₁ : z.val n ∈ U := Submodule.subset_span ⟨n,rfl⟩
    rw [h₀] at h₁
    exact (hn h₁).elim
  · exact congrArg Subrepresentation.toSubmodule h

omit [IsTopologicalGroup G] [Finite V] in
theorem reads_injective (hi : μ.IsIrreducible) (tr : N ≤ μ.ker) (z : Z μ)
    (nz : ∃ n : N, z.val n ≠ 0) :
    Function.Injective (read N tr z) := by
  refine (injective_iff_map_eq_zero _).mpr fun f h => ?_
  have le : ⊤ ≤ LinearMap.ker f := by
    rw [← spans hi tr z nz]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n,rfl⟩
    exact congrFun (congrArg Subtype.val h) n
  exact LinearMap.ext fun x => le (Submodule.mem_top (x := x))

omit [IsTopologicalGroup G] [TopologicalSpace G] [Finite V] in
theorem no_quotient (hi : μ.IsIrreducible) (d : finrank k V = 2)
    (ν : Representation k G k) (a : IntertwiningMap μ ν) : a = 0 := by
  rcases Representation.IsIrreducible.injective_or_eq_zero a with e|e
  · have le := LinearMap.finrank_le_finrank_of_injective (f := a.toLinearMap) e
    rw [d,Module.finrank_self] at le
    omega
  · exact e

include op in
theorem vanishes (ne : p ≠ q) (hi : μ.IsIrreducible) (d : finrank k V = 2)
    (tr : N ≤ μ.ker) (tn : N ≤ b.T.ker) (z : Z μ) (n : N) :
    z.val n = 0 := by
  by_contra h
  have hfin := finite_char b op tn
  have inj := reads_injective hi tr z ⟨n,h⟩
  have e : finrank k (Module.Dual k V) = finrank k (Z (trivR k N)) := by
    rw [Subspace.dual_finrank_eq,d,dim_char b op ne tn]
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp inj
  obtain ⟨y,hy,fix⟩ := invariant_char b op
  obtain ⟨f,rfl⟩ := onto y
  let a : IntertwiningMap μ (trivR k G) := ⟨f,by
    intro g
    apply inj
    refine Subtype.ext (funext fun i => ?_)
    change f (μ g (z.val i)) = f (z.val i)
    rw [← crossed tr z g i]
    exact fix g i⟩
  have hf : f = 0 := congrArg IntertwiningMap.toLinearMap (no_quotient hi d _ a)
  exact hy (by rw [hf,map_zero])

omit [IsTopologicalGroup G] [Finite V] in
theorem sign_primitive (two : (2 : k) ≠ 0) (s : G) (minus : ∀ v, μ s v = -v)
    (z : Z μ) (hz : ∀ n ∈ μ.ker, z.val n = 0) :
    ∃ t, ∀ g, z.val g = μ g t - t := by
  have h (g : G) : z.val (s*g) = z.val (g*s) := by
    have comm : μ (s*g) = μ (g*s) := by
      rw [map_mul,map_mul]
      exact LinearMap.ext fun v => by simp [minus]
    have hm : (g*s)⁻¹ * (s*g) ∈ μ.ker := by
      rw [MonoidHom.mem_ker,map_mul,comm,← map_mul,inv_mul_cancel,map_one]
    have e := z.2.2 (g*s) ((g*s)⁻¹ * (s*g))
    rwa [mul_inv_cancel_left,hz _ hm,map_zero,zero_add] at e
  refine ⟨(2 : k)⁻¹ • (-z.val s),fun g => ?_⟩
  have he := h g
  rw [z.2.2,z.2.2,minus] at he
  have f : μ g (-z.val s) - -z.val s = (2 : k) • z.val g := by
    rw [map_neg,neg_sub_neg,two_smul]
    rw [show μ g (z.val s) = -z.val g + z.val s - z.val g from
      (eq_sub_iff_add_eq.mpr he.symm)]
    abel
  rw [map_smul,← smul_sub,f,inv_smul_smul₀ two]

omit [IsTopologicalGroup G] [Finite V] in
def delta (lc : IsLocallyConstant μ) : V →ₗ[k] Z μ where
  toFun v := ⟨fun g => μ g v - v,lc.comp (fun f => f v - v),fun g h => by simp⟩
  map_add' x y := Subtype.ext (funext fun _ => by simp; abel)
  map_smul' x y := Subtype.ext (funext fun _ => by simp [smul_sub,-smul_eq_mul])

omit [IsTopologicalGroup G] [Finite V] in
theorem delta_inj (lc : IsLocallyConstant μ) (fixed : ∀ x, (∀ g, μ g x = x) → x = 0) :
    Function.Injective (delta lc) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => fixed x fun g => ?_
  exact sub_eq_zero.mp (congrFun (congrArg Subtype.val hx) g)

omit [TopologicalSpace G] [IsTopologicalGroup G] [Finite V] in
theorem no_fixed (hi : μ.IsIrreducible) (d : finrank k V = 2) (x : V)
    (hx : ∀ g, μ g x = x) : x = 0 := by
  let f : IntertwiningMap (trivR k G) μ := ⟨LinearMap.toSpanSingleton k V x,
    fun g => LinearMap.ext fun y => by simp [trivR,trivial_apply,hx]⟩
  rcases Representation.IsIrreducible.surjective_or_eq_zero f with h|h
  · have le := LinearMap.finrank_le_finrank_of_surjective (f := f.toLinearMap) h
    rw [d,Module.finrank_self] at le
    omega
  · have e : (1 : k) • x = 0 := DFunLike.congr_fun h 1
    simpa using e

theorem simple_zero (ne : p ≠ q) (lc : IsLocallyConstant μ)
    (hi : μ.IsIrreducible) (d : finrank k V = 2) (det : μ.ker ≤ b.T.ker)
    (choice : (¬ p ∣ μ.ker.index) ∨ ((2 : k) ≠ 0 ∧ ∃ s : G, ∀ v, μ s v = -v)) :
    D b.deg μ = 0 := by
  have onto : Function.Surjective (delta lc) := by
    intro z
    have h (n : G) (hn : n ∈ μ.ker) : z.val n = 0 :=
      vanishes b (op_ker lc) ne hi d le_rfl det z ⟨n,hn⟩
    suffices ∃ t, ∀ g, z.val g = μ g t - t by
      obtain ⟨t,ht⟩ := this
      exact ⟨t,Subtype.ext (funext fun g => (ht g).symm)⟩
    rcases choice with h₁|⟨ht,s,hs⟩
    · exact Probe.average_module μ z.val (fun g l => (z.2.2 g l).trans (add_comm ..))
        μ.ker h₁ 0 (fun g hg => by rw [h g hg,map_zero,sub_zero])
    · exact sign_primitive ht s hs z h
  have hZ := (LinearEquiv.ofBijective (delta lc)
    ⟨delta_inj lc (no_fixed hi d),onto⟩).finrank_eq
  have hH := Top.top_dim b SESUpgrade.assemblyStep lc
  have : Subsingleton (IntertwiningMap μ b.T) :=
    ⟨fun a c => (no_quotient hi d _ a).trans (no_quotient hi d _ c).symm⟩
  have h₀ : finrank k (IntertwiningMap μ b.T) = 0 := Module.finrank_zero_of_subsingleton
  rw [D,← hZ,hH,h₀]
  simp [FieldBase.deg,ne]

end ECPoints.Local.Euler

#print axioms ECPoints.Local.Euler.vanishes
#print axioms ECPoints.Local.Euler.simple_zero
