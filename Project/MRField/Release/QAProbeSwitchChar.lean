import MRField.Release.QAProbeRotation
import MRField.Release.QAProbeScalar
import MRField.Release.ScoutHostGrid
import MRField.Release.QACornerScale

/-! The matched order-p change character and its two signs on a
punctured sample. Only the two vertices and their distinguished sites
are used. In particular no rectangle event is needed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 6200
namespace QAProbe
open MRField MRField.Sampling MRField.Orbit QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Interpolation MRChecks.Power
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l M : ℕ}

variable {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)

open MRScout.Orient Topology ECPoints.Global ECPoints.Global.Cyclic
open ECPoints.Global.Procyclic Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization
namespace Panel
variable (j : Fin l) (ht : t ≤ m) (u v : F.Vertex)

def quotientChar : Hecke (Arch.number k) := Arch.idele k (F.χ v / F.χ u)

theorem away_read (z : F.Vertex) (y : F.OptionAt j)
    (hn : F.prime (z j) ≠ F.prime y) :
    reading (F.prime y) (Arch.idele k (F.χ z)) = 1 := by
  apply Ray.silent.mpr
  apply outside_ram F z _ (prime_out F y)
  intro i
  by_cases e : i = j
  · subst i
    exact hn
  exact F.distinct _ _ e

theorem sign_first (ne : F.prime (u j) ≠ F.prime (v j)) :
    reading (F.prime (u j)) (quotientChar F u v) =
      reading (F.prime (u j)) (r.each (u j)) ^ (-1 : ℤ) := by
  rw [quotientChar,map_div,map_div,away_read F j v _ ne.symm,reading_at,one_div,zpow_neg_one]

theorem sign_last (ne : F.prime (u j) ≠ F.prime (v j)) :
    reading (F.prime (v j)) (quotientChar F u v) =
      reading (F.prime (v j)) (r.each (v j)) ^ (1 : ℤ) := by
  rw [quotientChar,map_div,map_div,away_read F j u _ ne,reading_at,div_one,zpow_one]

include j in
theorem match_change :
    ∃ (η : GK (Arch.number k) →* Multiplicative (ZMod p)) (lc : LC₁ (𝓝) η),
      Match (galCharacter η lc) ((quotientChar F u v)^(p^(m+1)/p)) ∧
      ∀ g : SAV.GK k, tateChar p (η (Arch.group k g)).toAdd =
        (F.χ v / F.χ u) g ^ (p^(m+1)/p) := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  have kill (z : F.Vertex) : F.χ z ^ (p^(m+1)) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq (full_order F j z))
  have annihilated : ((quotientChar F u v)^(p^(m+1)/p))^p = 1 := by
    rw [← pow_mul,Nat.div_mul_cancel (dvd_pow_self p (Nat.succ_ne_zero m)),
      quotientChar,← map_pow,div_pow,kill,kill,div_one,map_one]
  obtain ⟨η,lc,ma⟩ := recover _ annihilated
  have eq : galCharacter η lc = (Arch.marks k (F.χ v / F.χ u)) ^ (p^(m+1)/p) := by
    apply GalChar.injective_hecke
    rw [(match_iff ..).mp ma,GalChar.hecke_pow]
    rfl
  refine ⟨η,lc,ma,fun g => ?_⟩
  rw [← galCharacter_apply η lc,eq,CFT.Char.pow_apply]
  change (F.χ v / F.χ u) ((Arch.group k).symm (Arch.group k g)) ^ _ = _
  rw [MulEquiv.symm_apply_apply]

theorem positive_turn (z : F.Vertex) (g : SAV.GK k) :
    turnAt F j ht true z g = Character.rotation (layer_order F j ht z) g :=
  inv_inv _

theorem switch_match (side : Bool) :
    ∃ (η : GK (Arch.number k) →* Multiplicative (ZMod p)) (lc : LC₁ (𝓝) η),
      Match (galCharacter η lc) ((quotientChar F u (face F u v {j}))^(p^(m+1)/p)) ∧
      ∃ c : ZMod p, c ≠ 0 ∧ ∀ g : SAV.GK k,
        residue p t (slopeAt F j ht side u v (Arch.group k g) j) =
          c * (η (Arch.group k g)).toAdd := by
  obtain ⟨η,lc,ma,eq⟩ := match_change F j u (face F u v {j})
  refine ⟨η,lc,ma,?_⟩
  let q := ratio F j ht true u v j
  have convert : ∀ g, QACorner.coordinate (q g) (residue p t (QAInterp.digit (q g))) :=
    fun g => QACorner.coordinate_sum _ _ (exponent_eq (q g))
  have signed : QACorner.Signed q (fun g => (η (Arch.group k g)).toAdd) := by
    left
    intro g
    rw [eq]
    simp only [q,ratio,MonoidHom.div_apply,positive_turn]
    exact QACorner.ratio_power _ _ ht g
  obtain ⟨c,hc,e⟩ := QACorner.signed_scale convert signed
  cases side with
  | true =>
    refine ⟨c,hc,fun g => ?_⟩
    rw [slopeAt,MulEquiv.symm_apply_apply]
    exact e g
  | false =>
    refine ⟨-c,neg_ne_zero.mpr hc,fun g => ?_⟩
    rw [show false = !true from rfl,slopeAt_other F j ht true u v _ (residue_pi p t),
      slopeAt,MulEquiv.symm_apply_apply,neg_mul]
    exact congrArg Neg.neg (e g)

end Panel
end QAProbe
#print axioms QAProbe.Panel.away_read
#print axioms QAProbe.Panel.sign_first
#print axioms QAProbe.Panel.sign_last
#print axioms QAProbe.Panel.match_change
#print axioms QAProbe.Panel.positive_turn
#print axioms QAProbe.Panel.switch_match
