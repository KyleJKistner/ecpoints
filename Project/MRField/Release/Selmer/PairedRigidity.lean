import MRField.Release.Selmer.Transfer

/-!
# Exact agreement up to a change of paired bases

For skew-Hermitian endpoints the two independent matrices in a comparison
can be replaced by a single change of basis and its inverse adjoint. Work
over an arbitrary commutative coefficient ring with a half, modulo a
star-stable nilpotent ideal. No hypothesis about the rank of the differential
or invertibility of any elementary divisor enters the proof.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.PairedRigidity
open Matrix Transfer Normalize
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {I : Ideal R} {M N H P Q : Matrix ι ι R} {k : ℕ}

private lemma inv_mod (hp : IsUnit P) (h : P.map (Ideal.Quotient.mk I) = 1) :
    (inverse hp).map (Ideal.Quotient.mk I) = 1 := by
  have b := congrArg (fun Z : Matrix ι ι R => Z.map (Ideal.Quotient.mk I)) (mul_inverse hp)
  simpa only [Matrix.map_mul, h, one_mul, Matrix.map_one _ (map_zero _) (map_one _)] using b

/-- The intermediate matrices of the zigzag can be arbitrary. -/
theorem single_step (nil : I ^ k = ⊥) (h : Joined I M N) : Step I M N := by
  induction h with
  | rel _ _ r => exact r
  | refl _ => exact ⟨1,1, by simp, by simp, by simp⟩
  | symm M N _ ih =>
    obtain ⟨P,Q,e,p,q⟩ := ih
    have hp := unit_of_one_mod nil p
    have hq := unit_of_one_mod nil q
    refine ⟨inverse hp,inverse hq,?_, inv_mod hp p,inv_mod hq q⟩
    apply hq.mul_left_cancel
    rw [← mul_assoc,← e,mul_assoc,mul_inverse,mul_one,← mul_assoc,mul_inverse,one_mul]
  | trans M N H _ _ ih jh =>
    obtain ⟨P,Q,e,p,q⟩ := ih
    obtain ⟨U,V,f,u,v⟩ := jh
    refine ⟨U*P,V*Q,?_,?_,?_⟩
    · rw [← mul_assoc,f,mul_assoc,e,mul_assoc]
    · rw [Matrix.map_mul,p,u,one_mul]
    · rw [Matrix.map_mul,q,v,one_mul]

variable [StarRing R] {t : R}

omit [Fintype ι] in
private lemma adj_mod (stable : ∀ x ∈ I, star x ∈ I)
    (p : P.map (Ideal.Quotient.mk I) = 1) :
    Pᴴ.map (Ideal.Quotient.mk I) = 1 := by
  have e : (P - 1).map (Ideal.Quotient.mk I) = 0 := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), p, sub_self]
  have f : (P - 1)ᴴ.map (Ideal.Quotient.mk I) = 0 :=
    zero_mod_iff.mpr fun i j => stable _ (zero_mod_iff.mp e j i)
  rwa [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.map_sub _ (map_sub _),
    Matrix.map_one _ (map_zero _) (map_one _), sub_eq_zero] at f

private def improve (t : R) (A : Matrix ι ι R) := 1 + t • (1 - A)

omit [StarRing R] in
private lemma improve_error (half : t + t = 1) (A : Matrix ι ι R) :
    1 - improve t A * A * improve t A = (1 - A) * (1 - A) * (1 - t • t • A) := by
  have comm : A * (1 - A) = (1 - A) * A := by rw [mul_sub,sub_mul,mul_one,one_mul]
  have h : improve t A * A * improve t A =
      A + (1 - A) * A + t • t • ((1 - A) * (1 - A) * A) := by
    unfold improve
    rw [add_mul, one_mul, Matrix.smul_mul, mul_add, mul_one, Matrix.mul_smul, add_mul,
      smul_add, comm, Matrix.smul_mul, mul_assoc (1-A) A, comm, ← mul_assoc,
      ← add_assoc, add_assoc A, ← add_smul, half, one_smul]
  rw [h, mul_sub _ 1 (t • t • A), mul_one, Matrix.mul_smul, Matrix.mul_smul,
    sub_add_eq_sub_sub,sub_add_eq_sub_sub,mul_sub (1-A) 1 A,mul_one]

private lemma improve_intertwine (half : t + t = 1) (skew : Mᴴ = -M)
    {A : Matrix ι ι R} (h : (A*M)ᴴ = -(A*M)) :
    M * (improve t A)ᴴ = improve t A * M := by
  rw [Matrix.conjTranspose_mul,skew,neg_mul,neg_inj] at h
  rw [improve,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Pairing.star_half half,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one,mul_add,add_mul,
    mul_one,one_mul,Matrix.mul_smul,Matrix.smul_mul,mul_sub,sub_mul,mul_one,one_mul,h]

omit [DecidableEq ι] in
private lemma conjugate_skew (P : Matrix ι ι R) (h : Mᴴ = -M) :
    (Pᴴ * M * P)ᴴ = -(Pᴴ * M * P) := by
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,h,neg_mul,mul_neg,mul_assoc]

private lemma correct (half : t + t = 1) (stable : ∀ x ∈ I, star x ∈ I)
    (skew : Mᴴ = -M) {A : Matrix ι ι R} (h : (A*M)ᴴ = -(A*M))
    (n m : ℕ) (pos : 0 < m) (nil : I ^ (m+n) = ⊥)
    (err : (1-A).map (Ideal.Quotient.mk (I ^ m)) = 0) :
    ∃ V : Matrix ι ι R, V.map (Ideal.Quotient.mk I) = 1 ∧ Vᴴ * (A*M) * V = M := by
  induction n generalizing A m with
  | zero =>
    rw [Nat.add_zero] at nil
    have e : 1 - A = 0 := Matrix.ext fun i j => by
      have a := zero_mod_iff.mp err i j
      rw [nil] at a
      exact a
    rw [← sub_eq_zero.mp e]
    exact ⟨1, by simp, by simp⟩
  | succ n ih =>
    have err₁ : (1-A).map (Ideal.Quotient.mk I) = 0 :=
      zero_mod_iff.mpr fun i j => Ideal.pow_le_self pos.ne' (zero_mod_iff.mp err i j)
    let U := improve t A
    have u : U.map (Ideal.Quotient.mk I) = 1 := by
      have e : (t • (1-A)).map (Ideal.Quotient.mk I) = 0 :=
        zero_mod_iff.mpr fun i j => I.mul_mem_left _ (zero_mod_iff.mp err₁ i j)
      rw [show U = 1 + t • (1-A) from rfl,Matrix.map_add _ (map_add _),e,add_zero,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have eq : Uᴴᴴ * (A*M) * Uᴴ = (U*A*U)*M := by
      rw [Matrix.conjTranspose_conjTranspose,mul_assoc,mul_assoc,improve_intertwine half skew h]
      simp only [mul_assoc,U]
    have sk := conjugate_skew Uᴴ h
    rw [eq] at sk
    have improved : (1 - U*A*U).map (Ideal.Quotient.mk (I ^ (m+1))) = 0 := by
      rw [pow_succ, show U = improve t A from rfl, improve_error half, Matrix.map_mul,
        mul_zero_mod err err₁,zero_mul]
    obtain ⟨V,v,hv⟩ := ih sk (m+1) (Nat.succ_pos _) (by
      rw [Nat.add_right_comm]; exact nil) improved
    refine ⟨Uᴴ*V, by rw [Matrix.map_mul,adj_mod stable u,v,one_mul], ?_⟩
    rw [← eq] at hv
    rw [Matrix.conjTranspose_mul]
    simpa only [mul_assoc] using hv

/-- Exact congruence over the whole target ring follows from the cochain
comparison, with no leading-order restriction on the two matrices. -/
theorem congruence (half : t + t = 1) (nil : I ^ k = ⊥)
    (stable : ∀ x ∈ I, star x ∈ I) (left : Mᴴ = -M) (right : Nᴴ = -N)
    (path : Joined I M N) :
    ∃ V : Matrix ι ι R, IsUnit V ∧ V.map (Ideal.Quotient.mk I) = 1 ∧ Vᴴ * N * V = M := by
  obtain ⟨P,Q,e,p,q⟩ := single_step nil path
  have eq : Pᴴ * N * P = Pᴴ * Q * M := by rw [mul_assoc,e,mul_assoc]
  have sk := conjugate_skew P right
  rw [eq] at sk
  obtain ⟨V,v,hv⟩ := correct half stable left sk k 1 (by decide)
    (by rw [Nat.add_comm,pow_succ,nil,Ideal.bot_mul]) (by
      rw [pow_one,Matrix.map_sub _ (map_sub _),Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.map_mul,adj_mod stable p,q,one_mul,sub_self])
  have u : (P*V).map (Ideal.Quotient.mk I) = 1 := by rw [Matrix.map_mul,p,v,one_mul]
  refine ⟨P*V,unit_of_one_mod nil u,u,?_⟩
  rw [← eq] at hv
  rw [Matrix.conjTranspose_mul]
  simpa only [mul_assoc] using hv

end Selmer.PairedRigidity

#print axioms Selmer.PairedRigidity.single_step
#print axioms Selmer.PairedRigidity.congruence
