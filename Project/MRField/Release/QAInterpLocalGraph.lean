import MRField.Release.QAInterpProper

/-! A local relation on the *original* lattice. It holds for any
integral divided coefficient that is a finite boundary at every level
for one fixed local action. The relation uses no division in the lattice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 960000
namespace QAInterp
open MRField MRField.Orbit SAV MRChecks.Power
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Local
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p t : ℕ} [hp : Fact p.Prime] {D : Marks k} {w : Site k}

theorem dec_mul {g h : SAV.GK k} (hg : g ∈ dec D w) (hh : h ∈ dec D w) :
    g*h ∈ dec D w := by
  change Arch.group k (g*h) ∈ decompAt _ _
  rw [map_mul]
  exact Subgroup.mul_mem _ hg hh

theorem comm_mark {g : SAV.GK k} (hg : g ∈ dec D w)
    {τ : SAV.GK k} (ht : Arch.group k τ ∈ inertiaAt (Arch.number k) (D.emb w)) :
    Arch.group k ((τ*g)⁻¹ * (g*τ)) ∈ inertiaAt (Arch.number k) (D.emb w) := by
  obtain ⟨a,ha⟩ := hg
  obtain ⟨b,hb,hb'⟩ := ht
  rw [map_mul,map_inv,map_mul,map_mul,← ha,← hb']
  refine ⟨(b*a)⁻¹ * (a*b),?_,by rw [map_mul,map_inv,map_mul,map_mul]⟩
  let N := (Local.inertia w.resPrime.val).subgroupOf (localGal (Arch.number k) (D.emb w))
  have h : a⁻¹ * b⁻¹ * (a⁻¹)⁻¹ ∈ N :=
    Subgroup.Normal.conj_mem (inferInstance : N.Normal) b⁻¹ (N.inv_mem hb) a⁻¹
  rw [inv_inv] at h
  rw [mul_inv_rev,← mul_assoc]
  exact N.mul_mem h hb

variable {φ : SAV.GK k →* Indices p t} {x : SAV.GK k → Trace A p t}

def BoundaryAt (A : AbVar k) (φ : SAV.GK k →* Indices p t) (D : Marks k) (w : Site k)
    (x : SAV.GK k → Trace A p t) := ∀ n, ∃ z : Points p t (Geom A), ∀ g ∈ dec D w,
      (x g).val n = scalar p t (φ g)⁻¹ • untwisted (pointAction A k) p t g z - z

theorem BoundaryAt.crossed (hx : BoundaryAt A φ D w x)
    {g h : SAV.GK k} (hg : g ∈ dec D w) (hh : h ∈ dec D w) :
    x (g*h) = x g + scalar p t (φ g)⁻¹ • actionOn A p t g (x h) := by
  apply Subtype.ext
  funext n
  let r := twisted (LastStep p t) (pointAction A k) φ
  obtain ⟨z,hz⟩ := hx n
  have e (u : SAV.GK k) (hu : u ∈ dec D w) : (x u).val n = r u z - z := by
    rw [hz u hu,scalar_smul]
    rfl
  change (x (g*h)).val n = (x g).val n +
    scalar p t (φ g)⁻¹ • untwisted (pointAction A k) p t g ((x h).val n)
  rw [scalar_smul]
  change (x (g*h)).val n = (x g).val n + r g ((x h).val n)
  rw [e _ (dec_mul hg hh),e _ hg,e _ hh,map_mul,end_mul,map_sub]
  abel

omit [NumberField k] in
theorem trace_killed (a : Trace A p t) (n : ℕ) : (p^n) • a.val n = 0 := by
  have h : (delta p t (Geom A) ^ n) (a.val n) = 0 := by
    induction n with
    | zero => rw [pow_zero,AddMonoid.End.one_apply,a.prop.1]
    | succ n ih =>
      rw [pow_succ (delta p t (Geom A)),end_mul,← pi_smul,a.prop.2,ih]
  exact (ramified p t (pointAction A k) 1 (IsLocallyConstant.const (1 : Indices p t))).killed h

theorem BoundaryAt.trivial (hx : BoundaryAt A φ D w x)
    {g : SAV.GK k} (hg : g ∈ dec D w) (quiet : Quiet A p g) (one : φ g = 1) :
    x g = 0 := by
  apply tower_ext
  intro n i
  obtain ⟨z,hz⟩ := hx n
  have he := hz g hg
  rw [one,inv_one,map_one,one_smul] at he
  have hn := trace_killed (x g) n
  rw [he] at hn ⊢
  exact sub_eq_zero.mpr (quiet (z.val i) n (congrFun (congrArg Subtype.val hn) i))

private theorem graph_sub {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (r : R) (x y z : M) (e : x + y = z + r • x) : (r - 1) • x = y - z := by
  rw [sub_smul,one_smul]
  apply sub_eq_sub_iff_add_eq_add.mpr
  rw [add_comm,← e]
  all_goals abel

theorem BoundaryAt.graph (hx : BoundaryAt A φ D w x)
    (safe : Safe A p w.resPrime) {g : SAV.GK k} (hg : g ∈ dec D w)
    {τ : SAV.GK k} (ht : Arch.group k τ ∈ inertiaAt (Arch.number k) (D.emb w)) :
    (scalar p t (φ τ)⁻¹ - 1) • x g =
      scalar p t (φ g)⁻¹ • actionOn A p t g (x τ) - x τ := by
  let c := (τ*g)⁻¹ * (g*τ)
  have hc := comm_mark hg ht
  have ht' : τ ∈ dec D w := inertiaAt_le_decompAt _ _ ht
  have hc' : c ∈ dec D w := inertiaAt_le_decompAt _ _ hc
  have h1 : φ c = 1 := by
    rw [show c = _ from rfl,map_mul,map_inv,map_mul,map_mul,mul_comm (φ τ),inv_mul_cancel]
  have hz : x c = 0 := hx.trivial hc' (safe (D.emb w) _ hc) h1
  have e := hx.crossed (dec_mul ht' hg) hc'
  rw [show τ*g*c = g*τ from mul_inv_cancel_left _ _,hz,map_zero,smul_zero,add_zero,
    hx.crossed hg ht',hx.crossed ht' hg,quiet_rep A τ (safe (D.emb w) _ ht)] at e
  exact graph_sub (scalar p t (φ τ)⁻¹) (x g) _ (x τ) e

end QAInterp
#print axioms QAInterp.comm_mark
#print axioms QAInterp.BoundaryAt.crossed
#print axioms QAInterp.trace_killed
#print axioms QAInterp.BoundaryAt.trivial
#print axioms QAInterp.BoundaryAt.graph
