import Selmer.Identification
import Selmer.ScalarRealization

/-!
# The signed entry from a local uniformizer

Let y be unramified, y(Frob)=1, and let κ be the Kummer character of
a uniformizer, in the trivialization at a mark. Write w for the desired
weight. The difference ψ+wκ is unramified. We exhibit the boundary
between ψ cup y and w times y cup κ before tracing, including the
unramified contribution.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.LocalSwitch
open Boundary Inflation CochainLift DualNumber
open scoped Selmer.Pairing

variable {k R Γ S : Type*} [Field k] [CommRing R] [Group Γ]
  {A : Sites Γ S} {v : S}

def liftGen (e : k →+* R) (y : Generator A k v) : Generator A R v where
  generate := y.generate
  y g := e (y.y g)
  add g h := by rw [y.add,map_add]
  inert g hg := by rw [y.inert g hg, map_zero]
  fr := by rw [y.fr, map_one]

variable (d : Direction Γ R) (χ : Γ →* R) (e : k →+* R)
  (y : Generator A k v) (κ : Direction (A.D v) k) (w : R)

theorem primitive (hχ : ∀ g, χ (A.loc v g) = 1) {t : R} (half : t+t=1)
    (same : ∀ g ∈ A.inertia v, d.ψ (A.loc v g) + w * e (κ.ψ g) = 0) :
    ∃ b, d₁ (χ.comp (A.loc v)) b =
       edge (A.atLocal d v) (χ.comp (A.loc v)) (liftGen e y).y -
         w • (fun g h => e (y.y g * κ.ψ h)) := by
  let δ : Direction (A.D v) R := {
    ψ := fun g => d.ψ (A.loc v g) + w * e (κ.ψ g)
    add := by
      intro g h
      rw [map_mul, d.add, κ.add, map_add, mul_add]
      abel }
  let Y := liftGen e y
  let b₀ := fun g => -t * δ.ψ (A.fr v) * Y.y g ^ 2
  have hb : d₁ (χ.comp (A.loc v)) b₀ =
      edge δ (χ.comp (A.loc v)) Y.y :=
    Y.edge_boundary δ hχ half same
  refine ⟨fun g => b₀ g + w * e (κ.ψ g) * Y.y g, ?_⟩
  funext g h
  have h₀ := congrFun (congrFun hb g) h
  simp only [d₁, edge, MonoidHom.comp_apply, hχ, one_mul, δ, Y, liftGen] at h₀
  simp only [d₁, edge, Sites.atLocal, MonoidHom.comp_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, hχ, one_mul, κ.add, map_add, map_mul, Y, liftGen, y.add]
  linear_combination h₀


variable [DecidableEq S]

theorem evaluate (tr : A.Top R →ₗ[R] R)
    (kill : ∀ z : LocalOne A R, tr (0, localD A χ z) = 0)
    (hχ : ∀ g, χ (A.loc v g) = 1) {t : R} (half : t+t=1)
    (same : ∀ g ∈ A.inertia v, d.ψ (A.loc v g) + w * e (κ.ψ g) = 0)
    (norm : tr (A.atPlace v (fun g h => e (y.y g * κ.ψ h))) = 1) :
    tr (0,(liftGen e y).supported (A.atLocal d v) χ) = w := by
  obtain ⟨b,hb⟩ := primitive d χ e y κ w hχ half same
  have eq : ((0, localD A χ (Pi.single v b)) : A.Top R) =
      (0,(liftGen e y).supported (A.atLocal d v) χ) -
        w • A.atPlace v (fun g h => e (y.y g * κ.ψ h)) := by
    apply Prod.ext
    · simp [Sites.atPlace]
    · funext l
      by_cases hl : l = v
      · subst l
        change d₁ (χ.comp (A.loc v)) _ = _ - w • ((Pi.single v (fun g h => e (y.y g * κ.ψ h)) : A.Local R) v)
        simpa only [localD,Generator.supported,Sites.atPlace,Prod.snd_sub,
          Pi.sub_apply,Pi.smul_apply,Pi.single_eq_same] using hb
      · funext a c
        simp [localD,Generator.supported,Sites.atPlace,hl,d₁]
  have h := kill (Pi.single v b)
  rw [eq,map_sub,map_smul,norm,smul_eq_mul,mul_one,sub_eq_zero] at h
  exact h

variable {Λ : Type*} [Group Λ] {H : Sites Λ S} {χ₀ : Λ →* k}
  {N : Λ → Filter Λ} {O : ∀ v, H.D v → Filter (H.D v)} [Fintype S]
  (s : Square H A) (T : ScalarRealization.Data H χ₀ N O)
  [Algebra k R] [FiniteDimensional k R]

theorem local_trace
    (kill : ∀ z : LocalOne A R, s.reduced (T.dual R) (0, localD A χ z) = 0)
    (hχ : ∀ g, χ (A.loc v g) = 1) {t : R} (half : t+t=1)
    (same : ∀ g ∈ A.inertia v, d.ψ (A.loc v g) + w * algebraMap k R (κ.ψ g) = 0)
    (norm : T.inv v (fun g h => y.y (s.r v g) * κ.ψ (s.r v h)) = 1) :
    s.reduced (T.dual R) (0,(liftGen (algebraMap k R) y).supported (A.atLocal d v) χ) = w := by
  apply evaluate d χ (algebraMap k R) y κ w _ kill hχ half same
  rw [T.reduced_value R s v (fun g h => y.y g * κ.ψ h), norm,map_one]

end Selmer.LocalSwitch

