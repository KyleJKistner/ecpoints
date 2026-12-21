import Selmer.LineDescent
import Selmer.WidthTwoGraphs

/-!
# Counting the local excess

At an effective prime use the perfect pairing on the two-dimensional
local line spaces. Width one contributes one via the tame representative
calculation. Width two contributes zero via the common scalar graph.
At all remaining good places only the usual unramified dimension is
needed. The contributions at the fixed places are kept as signed data.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Line
open Module Fintype
open scoped Classical

variable {k : Type*} [Field k]

/-- The pairing with the quotient-line space, in coordinates supplied
by local Tate duality. -/
def DualPlane (L M : Submodule k (k × k)) : Prop :=
  ∃ p : (k × k) ≃ₗ[k] ((k × k) →ₗ[k] k), ∀ u,
    u ∈ L ↔ ∀ x ∈ M, p u x = 0

theorem full_plane {L M : Submodule k (k × k)} (dual : DualPlane L M) (h : M = ⊥) :
    finrank k L = 2 := by
  obtain ⟨p,e⟩ := dual
  have full : L = ⊤ := by
    apply top_unique
    intro x _
    rw [e,h]
    intro y hy
    rw [Submodule.mem_bot] at hy
    rw [hy,map_zero]
  rw [full,finrank_top,WidthTwo.plane_dim]

theorem single_plane {L M : Submodule k (k × k)} (dual : DualPlane L M) (b : k)
    (graph : ∀ x : k × k, x ∈ M ↔ x.1 = b * x.2) :
    finrank k L = 1 := by
  obtain ⟨p,e⟩ := dual
  let f : (k × k) →ₗ[k] k := {
    toFun := fun x => p x (b,1)
    map_add' := fun _ _ => by simp
    map_smul' := fun _ _ => by simp }
  have nz : f ≠ 0 := by
    obtain ⟨u,hu⟩ := p.surjective (LinearMap.snd k k k)
    intro h
    have q : p u (b,1) = 0 := LinearMap.congr_fun h u
    rw [hu] at q
    exact one_ne_zero q
  have eq : L = LinearMap.ker f := by
    ext x
    rw [e,LinearMap.mem_ker]
    constructor
    · exact fun h => h _ ((graph (b,1)).mpr (mul_one b).symm)
    · intro h y hy
      have r : y = y.2 • (b, (1 : k)) :=
        Prod.ext (((graph y).mp hy).trans (mul_comm _ _)) (mul_one _).symm
      have z : p x (b,1) = 0 := h
      rw [r,map_smul,z,smul_zero]
  have h := Jump.codim_one f nz
  rw [WidthTwo.plane_dim] at h
  rw [eq]
  omega

theorem width_one_rank {G J : Type*} [Group G] [Group J] {A : Plane G k} (s : A.Site J)
    {L M : Submodule k (k × k)} (dual : DualPlane L M)
    (project : ∀ x ∈ M, ∃ y ∈ s.W, x = ((y s.F).2,(y s.T).2)) :
    finrank k L = 2 := by
  apply full_plane dual
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  obtain ⟨y,hy,rfl⟩ := project x hx
  exact Prod.ext (s.frobenius_image _ hy) (s.inertia_image _ (s.includeW hy))

theorem width_two_rank {L M : Submodule k (k × k)} (dual : DualPlane L M)
    (Y : Submodule k (WidthTwo.Local k)) (dim : finrank k Y = 2)
    (iso : WidthTwo.Isotropic Y)
    (trans : finrank k (Y ⊓ WidthTwo.U k : Submodule k (WidthTwo.Local k)) = 0)
    (project : ∀ x, x ∈ M ↔ ∃ y ∈ Y, x = (y.1.2,y.2.2)) :
    finrank k L = 1 := by
  obtain ⟨b,rfl⟩ := WidthTwo.graph_of_transverse dim iso trans
  apply single_plane dual b
  intro x
  rw [project]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact congrArg Prod.snd ((WidthTwo.mem_W b y).mp hy)
  · intro hx
    exact ⟨(b • (0,x.2),(0,x.2)),(WidthTwo.mem_W _ _).mpr rfl,Prod.ext hx rfl⟩

/-- Each good-place entry carries its width-one indicator, the local
invariant dimension and the dimension of the pulled-back condition. -/
inductive Good (k : Type*) [Field k] : Bool → ℕ → ℕ → Prop where
  | ordinary (h : ℕ) : Good k false h h
  | one {G J : Type} [Group G] [Group J] {A : Plane G k} (s : A.Site J)
      {L M : Submodule k (k × k)} (dual : DualPlane L M)
      (project : ∀ x ∈ M, ∃ y ∈ s.W, x = ((y s.F).2,(y s.T).2)) :
      Good k true 1 (finrank k L)
  | two {L M : Submodule k (k × k)} (dual : DualPlane L M)
      (Y : Submodule k (WidthTwo.Local k)) (dim : finrank k Y = 2)
      (iso : WidthTwo.Isotropic Y)
      (trans : finrank k (Y ⊓ WidthTwo.U k : Submodule k (WidthTwo.Local k)) = 0)
      (project : ∀ x, x ∈ M ↔ ∃ y ∈ Y, x = (y.1.2,y.2.2)) :
      Good k false 1 (finrank k L)

theorem Good.excess {w : Bool} {h d : ℕ} (a : Good k w h d) :
    d = h + (if w then 1 else 0) := by
  cases a with
  | ordinary h => simp
  | one s dual project => exact width_one_rank s dual project
  | two dual Y dim iso trans project => exact width_two_rank dual Y dim iso trans project

variable {L V R U Z T Γ I : Type*} [Group Γ] [Fintype I]
    [AddCommGroup L] [Module k L] [AddCommGroup V] [Module k V]
    [AddCommGroup R] [Module k R] [AddCommGroup U] [Module k U]
    [AddCommGroup Z] [Module k Z] [AddCommGroup T] [Module k T]
    {i : L →ₗ[k] V} {j : V →ₗ[k] R}

/-- Pass from the ordinary Euler formula and the direct sum of the
actual local conditions to the input of the correction theorem. The
last equality is supplied by Descent.dimension on the Selmer model. -/
theorem Diagram.euler_of_places (D : Diagram i j U Z T) (A : Plane Γ k)
    (flag : I → Bool) (h d : I → ℕ) (good : ∀ a, Good k (flag a) (h a) (d a))
    (fixedH fixedL count : ℕ)
    (ordinary : finrank k L + h0 A.m + (fixedH + ∑ a, h a) =
      finrank k U + h0 A.l + finrank k (LinearMap.ker D.m))
    (sum : finrank k D.IL = fixedL + ∑ a, d a)
    (descent : count + h0 A.l = finrank k D.SV) :
    D.Euler A (∑ a, if flag a then 1 else 0) count ((fixedL : ℤ) - fixedH) := by
  refine ⟨⟨_,ordinary,?_⟩,descent⟩
  rw [Finset.sum_congr rfl (fun a _ => (good a).excess),Finset.sum_add_distrib] at sum
  omega

end Selmer.Line

#print axioms Selmer.Line.width_one_rank
#print axioms Selmer.Line.width_two_rank
#print axioms Selmer.Line.Diagram.euler_of_places
