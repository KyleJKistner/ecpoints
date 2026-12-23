-- Adapted from OpenAI, Apache-2.0. Project import paths and audit prints for this selection.
module

public import OAI.NumberTheory.Transcendence.MumfordTate.D.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import MRField.Release.MRGeometry.Selected.Comparison

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.D

def TheoremD : Prop := AllThmD (Geometric Deep.comparisonPP)

end OAI.NumberTheory.Transcendence.MumfordTate.D

#print axioms OAI.NumberTheory.Transcendence.MumfordTate.D.TheoremD
