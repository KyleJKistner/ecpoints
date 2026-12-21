"""Sanity checks on the package and transcript. Run check.sh for proof checking."""
from pathlib import Path
import re, hashlib, subprocess, sys

if not __debug__: raise RuntimeError("Please run without Python optimization")
root=Path(__file__).resolve().parent
lean=root/'lean'
if (root/'SHA256SUMS').is_file():
    for line in (root/'SHA256SUMS').read_text().splitlines():
        digest,name=line.split('  ',1)
        assert hashlib.sha256((root/name).read_bytes()).hexdigest()==digest,name
dep=(lean/'DEPENDENCIES.txt').read_text()
assert dep.endswith("All selected dependencies were present.\n")
for needle in ["Selmer.SwitchRing.binary_frobenius","Selmer.SwitchRing.frobenius_of_realization","Selmer.SwitchRing.binary_family","Selmer.QuotientKernel.equiv","Selmer.ActionSwitch.Sources.Origin.identify_of_descent","Selmer.MixedModel.Data.Realizes.switch_endpoint"]:
    assert needle in dep,needle
assert len(re.findall(r'^Selmer\..+ depends transitively on$',dep,re.M))==29
for route in ['Frame.Arithmetic.orbit_sign','Frame.Arithmetic.Augment.orbit_total','Frame.Arithmetic.norm_family','Line.Poisson.Series.atom','Frame.Arithmetic.signed_family','Line.stratified','Line.poisson_bound','Frame.canonical_family','Frame.chart_site','Frame.wild_site','ArithInv.Spans.canonical_support',
              'HilbertScalar.primitive','ArithInv.Spans.exact','Line.correction_bound','PrimeWindow.adaptive']:
    assert route in dep,route
sources={p.stem for p in (lean/'Selmer').glob('*.lean')}
imports=set(re.findall(r'^import Selmer\.(\w+)$',(lean/'Selmer.lean').read_text(),re.M))
assert sources == imports, sources ^ imports
assert len(sources) == 433
script = (lean/'check.sh').read_text()
batches=re.findall(r'^check_batch (.*)$',script,re.M)
schedule={n:i for i,row in enumerate(batches) for n in row.split()}
assert sources == set(schedule) and len(sources)==sum(len(s.split()) for s in batches)
assert 'ours.size == '+str(len(sources)+1)+' ' in (lean/'Replay.lean').read_text()
for name in sources:
    content=(lean/'Selmer'/(name+'.lean')).read_text()
    for dep in re.findall(r'^import Selmer\.(\w+)$',content,re.M):
        assert schedule[dep]<schedule[name], (name,dep)
    assert not re.search(r'\b(?:axiom|admit|sorry|native_decide|unsafe|partial def)\b',content),name
log=(lean/'CHECKS.txt').read_text()
assert log.startswith('Lean (version 4.19.0')
assert 'Kernel replay passed' in log and 'Checking Selmer.lean\n' in log
assert not re.search('PANIC|uncaught exception|sorryAx|warning:|error:|failed|unknown declaration',log)
names=(lean/'REPEATED_NAMES.txt').read_text().splitlines()
assert all(a==b for a,b in (s.split() for s in names))
assert sorted(s.split()[0] for s in names)==sorted(re.findall(r'^Repeated signature (.*)$',log,re.M))
compiled=re.findall(r'^Checking Selmer/(\w+).lean$',log,re.M)
assert set(compiled)==sources and len(compiled)==len(sources)
replay=re.findall(r'^Selmer\.(\w+) +theorem declarations (\d+)$',log,re.M)
assert {x[0] for x in replay}==sources
assert sum(int(x[1]) for x in replay)==int(re.search(r'^(\d+) theorem declarations including',log,re.M).group(1))
for theorem in [
    'SwitchRing.Frame.Arithmetic.norm_family',
    'SwitchRing.Frame.Arithmetic.presentations_of_columns',
    'SwitchRing.Frame.Arithmetic.transport',
    'SwitchRing.Frame.Arithmetic.orbit_sign',
    'SwitchRing.Frame.Arithmetic.Augment.orbit_total',
    'SwitchRing.Frame.Arithmetic.Augment.signed_columns',
    'SwitchRing.Frame.Arithmetic.Augment.first_columns',
    'SwitchRing.Frame.Arithmetic.Augment.coordinate_total',
    'SwitchRing.Frame.Arithmetic.tuple_relations',
    'SwitchRing.Frame.Arithmetic.tupleModel',
    'SwitchRing.Frame.Arithmetic.scalar_forced',
    'SwitchRing.Frame.Arithmetic.induced_agree',
    'SwitchRing.Frame.Arithmetic.TateData.coefficient',
    'SwitchRing.Frame.Arithmetic.TateData.coefficient_precision',
    'SwitchRing.Frame.Arithmetic.TateData.coefficient_unique',
    'SwitchRing.Frame.Arithmetic.TateData.coefficient_injective',
    'SwitchRing.Frame.Arithmetic.TateData.domain',
    'SwitchRing.Frame.Arithmetic.TateData.WeilLevels.integral',
    'SwitchRing.Frame.Arithmetic.TateData.WeilLevels.lc_multiplier',
    'SwitchRing.Frame.Arithmetic.TateData.star_fixed',
    'SwitchRing.Frame.Arithmetic.TateData.multiplier_reduce',
    'SwitchRing.Frame.Arithmetic.TateData.multiplier_lc',
    'Line.Poisson.Series.atom',
    'Line.Poisson.Distribution.unique',
    'Line.Poisson.Series.exists_distribution',
    'SwitchRing.Frame.Arithmetic.signed_family',
    'SwitchRing.Frame.Arithmetic.of_columns',
    'SwitchRing.Frame.weil_frame',
    'SwitchRing.Frame.Arithmetic.universal_total',
    'Line.Record.fixed_quadratic',
    'Line.Process.fixed_estimates',
    'Line.Record.level_quadratic',
    'Line.retained_bound',
    'Line.Poisson.Weights.shift',
    'Line.Poisson.Independent.transfer',
    'Line.poisson_bound',
    'Line.stratified',
    'SwitchRing.Frame.from_generator',
    'SwitchRing.Frame.from_points',
    'SwitchRing.Frame.canonical_family',
    'SwitchRing.Frame.via_euler',
    'SwitchRing.Frame.chart_site',
    'SwitchRing.Frame.wild_site',
    'SwitchRing.Frame.Simultaneous.geometric',
    'SwitchRing.Baseline.changed_good',
    'GoodPlace.Omitted.preimage',
    'ArithInv.LocalRoots.surjective',
    'HilbertScalar.primitive',
    'ArithInv.Matches.normalize',
    'ArithInv.Spans.exact',
    'ArithInv.Spans.data_eq',
    'ArithInv.Spans.canonical',
    'ArithInv.Spans.canonical_support',
    'KummerPreimage.Tower.torsionSequence',
    'SwitchRing.geometric_family',
    'ArithDual.Cohomology.of_euler',
    'PrimeWindow.adaptive',
    'Conductors.Growth.joint',
    'Line.correction_bound',
    'SwitchRing.frobenius_of_realization',
    'SwitchRing.binary_frobenius',
    'SwitchRing.binary_marked',
    'SwitchRing.binary_family',
    'SwitchRing.integral_family',
    'SwitchRing.all_vectors',
    'SwitchRing.signed_action',
    'SwitchRing.prefix_signed',
    'SwitchRing.readAt_residue',
    'SwitchRing.readAt_change',
    'SwitchRing.readAt_star',
    'SwitchRing.Integral.local_control',
    'MixedTrace.Data.Input.common_matrix',
    'MixedTrace.Data.Input.leading',
    'MixedTrace.Data.Input.congruence',
    'PairedRigidity.congruence',
    'KummerPreimage.Ordinary.comparisons',
    'KummerPreimage.comparisons',
    'ActionSwitch.Sources.Origin.endpoint_of_descent',
    'MixedModel.Data.Realizes.switch_endpoint',
    'NonflatExample.obstruction',
    'LocalNorm.Data.intersection','LocalNorm.Data.normEquiv','Coprime.joint_values',
    'Coprime.translate','WidthTwo.planes_transition','WidthTwo.exact_transition','WidthTwo.localization_transfer',
    'Variation.equation_six','ActionSwitch.Sources.Origin.identify_of_descent',
    'ExcisionTrace.Retain.Added.joined','ContinuousTail.surjective_of_mark','OldContinuous.basis_descended',
    'Arithmetic.construct','Identification.identify','Auxiliary.marks','Auxiliary.brauer',
    'Transfer.arrow','Transfer.specialize','TraceExtension.extend_deformed','Jet.sim',
    'Residue.Data.mark','Reciprocity.reciprocity','RawFibre.leibniz','LocalQuotient.Source.generate',
    'BarSymmetry.transpose','CochainLift.Square.Admissible.realize','Active.global_of_local',
    'Subcomplex.Admissible.minimal_skew','Subcomplex.ordinaryJet','Subcomplex.shortJet',
    'Marked.conditional_prime_law','Marked.prime_selection','Marked.endpoint_of_history',
    'ClassCounts.bounded_counts','Kummer.Radicals.descend','Discrepancy.all_labels',
    'Boxes.exceptional','Repeats.retained','Relative.failure','GroupLaw.silent_probability',
    'Switch.one_switch','Transport.prescribe','Primitive.Cycles.finite_model',
    'Presentation.minimal_skew','Omission.span','Duality.specialization_map',
    'Excision.Compatible.of_unprojected','Excision.Compatible.leading_eq',
    'Witness.nonzero','Witness.direct','MatrixWitness.transpose_test','Precision.Example.distinct']:
    assert "'Selmer."+theorem+"' depends on axioms:" in log,theorem
result=subprocess.check_output([sys.executable, str(root/'finite_check.py')], text=True)
assert result==(root/'FINITE_CHECK.txt').read_text()
local=subprocess.check_output([sys.executable,str(root/'local_check.py')],text=True)
assert local==(root/'LOCAL_CHECK.txt').read_text()
print('Both finite examples reproduced.')
print(len(sources),'modules and the project root in the build log.')
print('\n'.join(log.splitlines()[-2:]))



images=subprocess.check_output([sys.executable,str(root/'check_images.py')],text=True)
assert images==(root/'IMAGE_CHECK.txt').read_text()
print(images,end='')

point=subprocess.check_output([sys.executable,str(root/'point_check.py')],text=True)
assert point==(root/'POINT_CHECK.txt').read_text()
print(point,end='')

assert (root/'SHA256SUMS').is_file()
skipped=(lean/'SKIPPED.txt').read_text().splitlines()
assert len(skipped)==14641 and f'Skipped {len(skipped)} unsafe or partial declarations.' in log
assert sum(s.startswith('true false ') for s in skipped)==14633
assert sum(s.startswith('false true ') for s in skipped)==8
assert len(replay)==len(sources)
assert 'Selmer.SwitchRing.Frame.Arithmetic.norm_family.' in (lean/'Statements.txt').read_text()
print('Package checks passed. To run Lean itself, use lean/check.sh.')
