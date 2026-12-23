import MRField.Generator

/-!
# Primitive elements modulo torsion

A homomorphism to the integers detects positive rank. Precompose it with
powers of the parameter and stop just before its image lies inside pℤ.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

variable {M : Type} [AddCommGroup M]

theorem integer_witness [fg : Module.Finite ℤ M] (x : M) (hx : InfiniteOrder x) :
    ∃ (f : M →+ ℤ) (y : M), f y = 1 := by
  have : AddGroup.FG M := Module.Finite.iff_addGroup_fg.mp fg
  obtain ⟨n,I,fi,q,hq,e,⟨u⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod M
  cases n with
  | zero =>
    have : ∀ i, NeZero (q i ^ e i) := fun i => ⟨pow_ne_zero _ (hq i).ne_zero⟩
    have : Subsingleton (Fin 0 →₀ ℤ) := ⟨fun f g => Finsupp.ext (fun i => Fin.elim0 i)⟩
    have : Finite (DirectSum I (fun i => ZMod (q i ^ e i))) :=
      Finite.of_injective (fun f : Π₀ i, ZMod (q i ^ e i) => fun i => f i)
        (fun _ _ h => DFunLike.coe_injective h)
    have : Finite M := Finite.of_injective u u.injective
    exact (hx _ Nat.card_pos card_nsmul_eq_zero').elim
  | succ n =>
    let ev : (Fin (n+1) →₀ ℤ) →+ ℤ :=
      ⟨⟨fun f => f 0,rfl⟩,fun _ _ => rfl⟩
    refine ⟨(ev.comp (AddMonoidHom.fst _ _)).comp u.toAddMonoidHom,
      u.symm (Finsupp.single 0 1,0),?_⟩
    change (u (u.symm _)).1 0 = _
    rw [u.apply_symm_apply,Finsupp.single_eq_same]

def Primitive (D : AddMonoid.End M) (x : M) : Prop := ∀ y, InfiniteOrder (x - D y)

theorem Primitive.infinite {D : AddMonoid.End M} {x : M} (h : Primitive D x) :
    InfiniteOrder x := by simpa using h 0

theorem exists_primitive [Module.Finite ℤ M] {p e : ℕ} (hp : p.Prime)
    (D : AddMonoid.End M) (hd : ∀ y, ∃ z, (D ^ e) y = p • z)
    (x : M) (hx : InfiniteOrder x) : ∃ y, Primitive D y := by
  obtain ⟨f,w,hw⟩ := integer_witness x hx
  let S := fun n : ℕ => ∀ y : M, (p:ℤ) ∣ f ((D ^ n) y)
  have he : ∃ n, S n := by
    refine ⟨e,fun y => ?_⟩
    obtain ⟨z,hz⟩ := hd y
    exact ⟨f z,by rw [hz,map_nsmul,nsmul_eq_mul]⟩
  have hs := Nat.find_spec he
  have hs₀ : ¬ S 0 := by
    intro h
    have t := h w
    rw [pow_zero,AddMonoid.End.one_apply,hw] at t
    exact hp.ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast t))
  have hpos : Nat.find he ≠ 0 := fun h => hs₀ (h ▸ hs)
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hprev : ¬ S b := Nat.find_min he (by omega)
  rw [hb] at hs
  unfold S at hprev
  push Not at hprev
  obtain ⟨y,hy⟩ := hprev
  refine ⟨y,fun t m hm h => ?_⟩
  have t₁ := congrArg (fun v => f ((D ^ b) v)) h
  simp only [map_nsmul,map_sub,map_zero,nsmul_eq_mul] at t₁
  have t₂ := sub_eq_zero.mp ((mul_eq_zero.mp t₁).resolve_left (by positivity))
  apply hy
  rw [t₂,← end_mul,← pow_succ]
  exact hs t

end MRField
#print axioms MRField.exists_primitive
