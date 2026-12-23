-- Adapted from OpenAI, Apache-2.0. Project import paths and audit prints for this selection.
module

public import MRField.Release.MRGeometry.Selected.ComparisonTheorem
public import MRField.Release.MRGeometry.Selected.TheoremG
import OAI.NumberTheory.Transcendence.MumfordTate.G.Literal
import OAI.NumberTheory.Transcendence.MumfordTate.G.Native
import OAI.NumberTheory.Transcendence.MumfordTate.G.Split

/-! # Comparison theorem including native-coefficient assertions -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.G

open Groups.RSys

theorem ComparisonTheorem.assemblyStep (h : TheoremG) :
    ComparisonTheorem where
  applicability := h.applicability
  closed := h.comparison.toGeoClosed
  tate := h.comparison.tate
  absolute := h.comparison.absolute
  literal := literalResults h.comparison h.applicability.adequacy
  conclusions X hx := by
    have c := h.comparison
    have hc := c.comparison X hx
    have hn := nativeTheorem _ _ X
      (c.deRham X hx) (c.crystalline X hx) hc (c.classes X hx)
    exact {
      results := hc
      native := hn
      split := splitTheorem _ _ X hc hn.components
      relations := c.relations X hx
      height := c.height X hx
      goodEtale := c.goodEtale X hx
      crystalline := c.crystalline X hx
      frobenius := c.classes X hx
    }

end OAI.NumberTheory.Transcendence.MumfordTate.G

#print axioms OAI.NumberTheory.Transcendence.MumfordTate.G.ComparisonTheorem.assemblyStep
