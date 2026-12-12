import FormalSLT.Applications.EnsembleBrierRisk

open FormalSLT.Applications.EnsembleBrierRisk
open FormalSLT.Applications.IidBrierRiskCertificate (fixedClass_event)

#check fixedClass_event
#check pair_measurable
#check pair_mem
#check blend_risk_le
#check sum_pair_powers
#check statistics
#check blend_eq_pairs
#check blend_sample_mean
#check anytime_blend_event
#check fixed_blend_event
#check optimal_two
#print axioms fixedClass_event
#print axioms pair_measurable
#print axioms pair_mem
#print axioms blend_risk_le
#print axioms sum_pair_powers
#print axioms statistics
#print axioms blend_eq_pairs
#print axioms blend_sample_mean
#print axioms anytime_blend_event
#print axioms fixed_blend_event
#print axioms optimal_two
