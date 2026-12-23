import MRField.Release.Selmer.ProjectiveTablesFibre
import MRField.Release.Selmer.RowsReduction

/-!
# Reduction of the scalar trace

The trace is defined on all raw compact cochains. Its reduction through a
surjective coefficient map is unique. The descent condition only concerns
continuous primitives, which lift by composition with a set-theoretic section.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ResidualRows
open Primitive Bar Boundary Subcomplex RawFibre ProjectiveTables TraceExtension

variable {E k Γ S : Type*} [CommRing E] [Field k] [Group Γ]
  (A : Sites Γ S) {ρ : E →+* k}

theorem top_surjective (hρ : Function.Surjective ρ) : Function.Surjective (top A ρ) := by
  choose s hs using hρ
  intro z
  refine ⟨TraceExtension.change A s z, Prod.ext ?_ ?_⟩
  · funext g h l
    exact hs _
  · funext v g h
    exact hs _

theorem top_add (ρ : E →+* k) (x y : A.Top E) :
    top A ρ (x+y) = top A ρ x + top A ρ y := by
  apply Prod.ext
  · funext g h l
    exact map_add ρ _ _
  · funext v g h
    exact map_add ρ _ _

theorem top_smul (ρ : E →+* k) (r : E) (x : A.Top E) :
    top A ρ (r • x) = ρ r • top A ρ x := by
  apply Prod.ext
  · funext g h l
    exact map_mul ρ _ _
  · funext v g h
    exact map_mul ρ _ _

theorem trace_congr [Finite E] (tr : A.Top E →ₗ[E] E) {x y : A.Top E}
    (e : top A ρ x = top A ρ y) : ρ (tr x) = ρ (tr y) := by
  let I := RingHom.ker ρ
  have htop : I • (⊤ : Submodule E E) = I := Ideal.mul_top I
  have h : x - y ∈ I • (⊤ : Submodule E (A.Top E)) := by
    rw [equiv_mem I (pack A E).symm, fun_mem]
    intro i
    have eq := congrArg (pack A k) e
    change pack A k (TraceExtension.change A ρ x) =
      pack A k (TraceExtension.change A ρ y) at eq
    rw [change_pack,change_pack] at eq
    change (pack A E (x-y)) i ∈ _
    rw [map_sub,Pi.sub_apply,htop,RingHom.mem_ker,map_sub,sub_eq_zero]
    exact congrFun eq i
  have ht := map_mem I tr h
  rw [htop, RingHom.mem_ker, map_sub, map_sub, sub_eq_zero] at ht
  exact ht

theorem trace_exists [Finite E] (hρ : Function.Surjective ρ) (tr : A.Top E →ₗ[E] E) :
    ∃ tr₀ : A.Top k →ₗ[k] k, ∀ z, tr₀ (top A ρ z) = ρ (tr z) := by
  choose s hs using top_surjective A hρ
  let f (x : A.Top k) := ρ (tr (s x))
  have hf (x : A.Top E) : f (top A ρ x) = ρ (tr x) :=
    trace_congr A tr (hs (top A ρ x))
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ }, hf⟩
  · intro x y
    obtain ⟨a,rfl⟩ := top_surjective A hρ x
    obtain ⟨b,rfl⟩ := top_surjective A hρ y
    rw [← top_add, hf,hf,hf,map_add,map_add]
  · intro c x
    obtain ⟨r,rfl⟩ := hρ c
    obtain ⟨a,rfl⟩ := top_surjective A hρ x
    rw [← top_smul,hf,hf,map_smul,smul_eq_mul,map_mul]
    rfl

def reducedTrace [Finite E] (hρ : Function.Surjective ρ) (tr : A.Top E →ₗ[E] E) :
    A.Top k →ₗ[k] k :=
  (trace_exists A hρ tr).choose

theorem reducedTrace_spec [Finite E] (hρ : Function.Surjective ρ) (tr : A.Top E →ₗ[E] E)
    (z : A.Top E) : reducedTrace A hρ tr (top A ρ z) = ρ (tr z) :=
  (trace_exists A hρ tr).choose_spec z

variable {A} {tr : A.Top E →ₗ[E] E} {tr₀ : A.Top k →ₗ[k] k}
  {χ : Γ →* E} {χ₀ : Γ →* k} {N : Γ → Filter Γ} {M : ∀ v, A.D v → Filter (A.D v)}

theorem trace_unique [Finite E] (hρ : Function.Surjective ρ)
    (trace : ∀ z, tr₀ (top A ρ z) = ρ (tr z)) : tr₀ = reducedTrace A hρ tr := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := top_surjective A hρ x
  rw [trace,reducedTrace_spec]

theorem trace_descends (hρ : Function.Surjective ρ)
    (trace : ∀ z, tr₀ (top A ρ z) = ρ (tr z)) (hχ : ∀ g, ρ (χ g) = χ₀ g)
    (kill : Descends A χ tr N M) : Descends A χ₀ tr₀ N M := by
  intro a b ha hb
  obtain ⟨x,hx,ex⟩ := c2_lift hρ ha
  choose y hy ey using fun v => c1_lift hρ (hb v)
  have e : top A ρ (cob A χ x y) = cob A χ₀ a b := by
    apply Prod.ext
    · funext g h l
      simp only [top,cob,s2,d₂,map_sub,map_add,map_mul,hχ,ex]
    · funext v g h
      simp only [top,cob,Sites.restrict₂,s1,MonoidHom.comp_apply,Pi.sub_apply,
        map_sub,map_add,map_mul,hχ,ex,ey]
  rw [← e,trace,kill _ _ hx hy,map_zero]

theorem reducedTrace_descends [Finite E] (hρ : Function.Surjective ρ)
    (hχ : ∀ g, ρ (χ g) = χ₀ g) (kill : Descends A χ tr N M) :
    Descends A χ₀ (reducedTrace A hρ tr) N M :=
  trace_descends hρ (reducedTrace_spec A hρ tr) hχ kill

end Selmer.ResidualRows

#print axioms Selmer.ResidualRows.trace_exists
#print axioms Selmer.ResidualRows.trace_unique
#print axioms Selmer.ResidualRows.trace_descends
#print axioms Selmer.ResidualRows.reducedTrace_descends
