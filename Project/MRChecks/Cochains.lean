import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel

/-!
# Signs in the missing-corner calculation

All formulas use inhomogeneous group cochains. The algebra works with
an arbitrary coefficient action on the target of the pairing.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Cochains

variable {G : Type} [Group G]
variable {M N A : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup A]
variable [DistribMulAction G M] [DistribMulAction G N] [DistribMulAction G A]

def d1 (x : G → M) (g h : G) : M := g • x h - x (g * h) + x g

def d2 (b : G → G → A) (g h k : G) : A :=
  g • b h k - b (g*h) k + b g (h*k) - b g h

def Crossed (x : G → M) : Prop := ∀ g h, x (g * h) = x g + g • x h

def cup (B : M →+ N →+ A) (x : G → M) (y : G → N) (g h : G) : A :=
  B (x g) (g • y h)

def Equivariant (G : Type) [Group G] [DistribMulAction G M] [DistribMulAction G N]
    [DistribMulAction G A] (B : M →+ N →+ A) : Prop :=
  ∀ (g : G) u v, g • B u v = B (g • u) (g • v)

theorem d2_cup (B : M →+ N →+ A) (he : Equivariant G B)
    (x : G → M) (y : G → N) (hy : Crossed y) (g h k : G) :
    d2 (cup B x y) g h k = B (d1 x g h) ((g*h) • y k) := by
  simp only [d2, cup, d1, hy h k, he g, smul_add, mul_smul, map_sub, map_add,
    AddMonoidHom.sub_apply, AddMonoidHom.add_apply]
  abel

variable {S : Type} [CommRing S] [Module S M] [Module S A] [SMulCommClass G S A]

def psiCup (ψ : G → S) (b : G → A) (g h : G) : A := ψ g • (g • b h)

theorem d2_psiCup (ψ : G → S) (hψ : ∀ g h, ψ (g*h) = ψ g + ψ h)
    (b : G → A) (g h k : G) :
    d2 (psiCup ψ b) g h k = -(ψ g • (g • d1 b h k)) := by
  simp only [d2, psiCup, hψ, d1, mul_smul, add_smul, smul_add, smul_sub]
  rw [smul_comm g (ψ h)]
  abel

theorem d2_sub (x y : G → G → A) (g h k : G) :
    d2 (fun a b => x a b - y a b) g h k = d2 x g h k - d2 y g h k := by
  simp only [d2, smul_sub]
  abel

/-- Subtracting the secondary cochain removes the whole character term. -/
theorem variation (B : M →+ N →+ A) (he : Equivariant G B)
    (hs : ∀ (t : S) x y, B (t • x) y = t • B x y)
    (x y : G → M) (z : G → N) (hz : Crossed z)
    (ψ : G → S) (hψ : ∀ g h, ψ (g*h) = ψ g + ψ h)
    (b : G → A) (hb : ∀ g h, d1 b g h = cup B x z g h) (g h k : G) :
    d2 (fun i j => cup B y z i j - psiCup ψ b i j) g h k =
      B (d1 y g h + ψ g • (g • x h)) ((g*h) • z k) := by
  rw [d2_sub, d2_cup B he _ z hz, d2_psiCup _ hψ, hb]
  simp only [cup, he g, map_add, AddMonoidHom.add_apply, hs, mul_smul, sub_neg_eq_add]

section top
variable {M' N' A' F : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup A']
  [DistribMulAction G M'] [DistribMulAction G N'] [DistribMulAction G A']

/-- The global two-cocycle identity. The hypotheses keep separate
the two defect equations and compatibility on the top coefficient. -/
theorem corrected_cocycle (B : M →+ N →+ A) (he : Equivariant G B)
    (hs : ∀ (t : S) x y, B (t • x) y = t • B x y)
    (B' : M' →+ N' →+ A') (he' : Equivariant G B')
    (x y : G → M) (z : G → N) (hz : Crossed z)
    (ψ : G → S) (hψ : ∀ g h, ψ (g*h) = ψ g + ψ h)
    (b : G → A) (hb : ∀ g h, d1 b g h = cup B x z g h)
    (δ : G → M') (z' : G → N') (hz' : Crossed z')
    (proj : A →+ A') (hp : ∀ (g : G) a, proj (g • a) = g • proj a)
    (f : G → G → F) (t : F → M) (s : F → M')
    (hd : ∀ g h, d1 y g h + ψ g • (g • x h) = t (f g h))
    (hd' : ∀ g h, d1 δ g h = s (f g h))
    (hpair : ∀ (a : F) (g k : G), B' (s a) (g • z' k) = proj (B (t a) (g • z k)))
    (g h k : G) :
    d2 (fun i j => cup B' δ z' i j - proj (cup B y z i j - psiCup ψ b i j)) g h k = 0 := by
  have comp (b₂ : G → G → A) :
      d2 (fun i j => proj (b₂ i j)) g h k = proj (d2 b₂ g h k) := by
    simp only [d2, map_sub, map_add, hp]
  rw [d2_sub, comp (fun i j => cup B y z i j - psiCup ψ b i j),
    d2_cup B' he' δ z' hz', variation B he hs x y z hz ψ hψ b hb, hd, hd', hpair]
  exact sub_self _

end top

section commutators

def comm (u v : G) : G := u * v * u⁻¹ * v⁻¹

theorem comm_mul (u v : G) : comm u v * (v * u) = u * v := by
  simp [comm, mul_assoc]

/-- The identity before specializing the two operators to the inertia
and the old Frobenius data. -/
theorem crossed_comm (x : G → M) (hx : Crossed x) (u v : G)
    (h : ∀ a : M, comm u v • a = a) :
    x (comm u v) = (u • x v - x v) - (v • x u - x u) := by
  have e := hx (comm u v) (v * u)
  rw [comm_mul, h, hx u, hx v] at e
  rw [eq_sub_iff_add_eq.mpr e.symm]
  abel

theorem crossed_comm_kernel (x : G → M) (hx : Crossed x) (u v : G)
    (hu : ∀ a : M, u • a = a) (hv : ∀ a : M, v • a = a) :
    x (comm u v) = 0 := by
  have h (a : M) : comm u v • a = a := by
    have e := congrArg (fun w : G => w • a) (comm_mul u v)
    simpa only [mul_smul,hu,hv] using e
  rw [crossed_comm x hx u v h, hu, hv]
  abel

/-- Exact translation on the secondary cochain, with the order of the two
entries in the dual pairing kept explicit. -/
theorem secondary_comm (B : M →+ N →+ A)
    (x : G → M) (hx : Crossed x) (z : G → N) (b : G → A)
    (hb : ∀ g h, d1 b g h = cup B x z g h) (u v : G)
    (hu : ∀ a : M, u • a = a) (hv : ∀ a : M, v • a = a)
    (hu' : ∀ a : N, u • a = a) (hv' : ∀ a : N, v • a = a)
    (hu'' : ∀ a : A, u • a = a) (hv'' : ∀ a : A, v • a = a) :
    b (comm u v) = -B (x u) (z v) + B (x v) (z u) := by
  have hc (a : A) : comm u v • a = a := by
    have e := congrArg (fun w : G => w • a) (comm_mul u v)
    simpa only [mul_smul, hu'', hv''] using e
  have e₁ := hb u v
  have e₂ := hb v u
  have e₃ := hb (comm u v) (v*u)
  simp only [d1, cup, comm_mul, hc, hu'', hv'', hu', hv',
    crossed_comm_kernel x hx u v hu hv, map_zero, AddMonoidHom.zero_apply] at e₁ e₂ e₃
  rw [← e₁, ← e₂]
  have h : b (comm u v) = -(b (v * u) - b (u * v)) := by
    exact eq_neg_of_add_eq_zero_right e₃
  rw [h]
  abel

end commutators
end MRChecks.Cochains
#print axioms MRChecks.Cochains.corrected_cocycle
#print axioms MRChecks.Cochains.secondary_comm
