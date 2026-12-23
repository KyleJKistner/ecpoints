-- Adapted from OpenAI, Apache-2.0. Project import paths and audit prints for this selection.
module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.FinalDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Actual
public import MRField.Release.MRGeometry.Selected.Comparison


@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.G

open Deep

structure TheoremG : Prop where
  comparison : Final (Geometric comparisonPP) tateSys
  applicability : ActualSystems comparisonPP

end OAI.NumberTheory.Transcendence.MumfordTate.G

#print axioms OAI.NumberTheory.Transcendence.MumfordTate.G.TheoremG
