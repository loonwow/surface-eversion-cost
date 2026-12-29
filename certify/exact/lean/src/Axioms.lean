/- Lists the axioms behind every main theorem; also checks that the theory is not empty (ℚ is an instance). -/
import Final
import Cell
import Lagrange
open Cert
example (W dW : Rat → Rat) (Imm : Rat → Prop) (pi : Rat) := final W dW Imm pi
-- (a) Taylor models
#print axioms normK_sound
#print axioms norm_sound
#print axioms norm_I0
#print axioms clip_shift
#print axioms mulT_sound
#print axioms mul_sound
#print axioms add_sound
#print axioms sub_sound
#print axioms neg_sound
#print axioms scale_sound
#print axioms widen_sound
#print axioms sup_sound
#print axioms supQ_sound
#print axioms shiftUp_sound
#print axioms shiftDn_sound
#print axioms inverse_bound
#print axioms inverseFrom_sound
#print axioms isqrt_sound
-- (b) B7, B8
#print axioms g_pos
#print axioms rel_bound
#print axioms integrand_rel
#print axioms polyInt_sound
#print axioms nodeTail_sound
#print axioms disc_nonzero
#print axioms disc_bound
#print axioms discTail_sound
-- (c) C1-C5
#print axioms interp_reproduces
#print axioms tl_sound
#print axioms ubJ_sound
#print axioms slope_neg
#print axioms covers_sound
#print axioms job_sound
#print axioms certificate
-- (d)
#print axioms jobK_sound
#print axioms final
-- (e) B2
#print axioms b2_chart
#print axioms b2_mono
#print axioms b2_surj
#print axioms b2_sectors
#print axioms b2_cover
