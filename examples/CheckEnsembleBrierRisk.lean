import FormalSLT.Applications.EnsembleBrierRisk

open FormalSLT.Applications.EnsembleBrierRisk
open FormalSLT.Applications.IidBrierRiskCertificate (fixedClass_event)

#check fixedClass_event
#check blend_eq_pairs
#check blend_sample_mean
#check anytime_blend_event
#check fixed_blend_event
#check optimal_two
#print axioms fixedClass_event
#print axioms blend_eq_pairs
#print axioms blend_sample_mean
#print axioms anytime_blend_event
#print axioms fixed_blend_event
#print axioms optimal_two
