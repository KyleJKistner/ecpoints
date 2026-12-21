import Bridge.ThetaLift
import Bridge.ThetaMap

/-!
# Naturality of the scalar comparing three lifts

Read the rational functions on a cofinite set of points. This
allows scalar extension using the pointwise Weil formulas alone.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200
namespace ECPoints.Theta
open OAI.NumberTheory.Transcendence Modularity EC EC.Pairing Filter
variable {K M : Type} [Field K] [Field M] [IsAlgClosed K] [IsAlgClosed M]
  {E : EC K} (n : ℕ) (A B X Y : E.Pt)

theorem lift_value : Values (lift n A X) (value n A X) :=
  ((chordFn_val (A+X) n).sub (chordFn_val A n)).translate (-A)

theorem scalar_value (hx : n • X = 0) (hy : n • Y = 0) :
    ∀ᶠ Z : E.Pt in cofinite,
      value n B Y Z * value n A X (Z+Y) / value n (A+B) (X+Y) Z =
        (scalar n A B X Y).toMul.val := by
  refine Values.unique ?_ (Values.const (scalar n A B X Y))
  rw [scalar_spec _ _ _ _ _ hx hy]
  exact ((lift_value n B Y).add ((lift_value n A X).translate Y)).sub (lift_value n (A+B) (X+Y))

theorem scalar_map (hx : n • X = 0) (hy : n • Y = 0) (i : K →+* M) :
    (scalar n (A.map i) (B.map i) (X.map i) (Y.map i)).toMul.val =
       i (scalar n A B X Y).toMul.val := by
  have ex : n • X.map i = 0 := by rw [← Pt.map_nsmul,hx,Pt.map_zero]
  have ey : n • Y.map i = 0 := by rw [← Pt.map_nsmul,hy,Pt.map_zero]
  have h := (Pt.map_injective (E := E) i.injective).tendsto_cofinite.eventually
    (scalar_value n (A.map i) (B.map i) _ _ ex ey)
  have g := (add_left_injective Y).tendsto_cofinite.eventually (value_map n A X i)
  obtain ⟨Z,hZ,h₁,h₂,h₃,h₄⟩ := (h.and ((scalar_value n A B X Y hx hy).and
    ((value_map n B Y i).and (g.and (value_map n (A+B) (X+Y) i))))).exists
  rw [← hZ,← h₁,map_div₀,map_mul,← Pt.map_add,← Pt.map_add,← Pt.map_add,h₂,h₃,h₄]

end ECPoints.Theta
#print axioms ECPoints.Theta.scalar_map
#print axioms ECPoints.Theta.pair_is_weil
