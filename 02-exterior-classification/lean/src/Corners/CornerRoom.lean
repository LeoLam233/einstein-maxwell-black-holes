import C30RSeat03CornerJet
import C30RSeat03CornerMargin
open Set Filter Function Matrix
open scoped BigOperators Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- Maximal local parameter domain read from the same regular chart and the
unrescaled original screen. It is not an externally supplied ellipticity budget. -/
def c30rCornerPhysicalRoom (G : C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ y₁ y₂ L p : ℝ)
    (U : Set C30RCornerCoord) : Set C30RCornerParameter :=
  {w | c30rCornerRegEvent κ y₁ y₂ w∈U ∧ 0<w.2.2 1 ∧
    (c30rCornerParamMetric G κ y₁ y₂ w).det<0 ∧ 0<c30rCornerParamPressure G κ y₁ y₂ L p w}

theorem c30r_same_smooth_regular_wedge_produces_its_own_open_graph_room
    (G : C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ y₁ y₂ L p : ℝ)
    (U : Set C30RCornerCoord) (oU : IsOpen U) (reg : ∀ i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U) :
    IsOpen (c30rCornerPhysicalRoom G κ y₁ y₂ L p U) ∧
    ContDiffOn ℝ ∞ (c30rCornerParamMean G κ y₁ y₂ L p) (c30rCornerPhysicalRoom G κ y₁ y₂ L p U) := by
  let A := c30rCornerRegEvent κ y₁ y₂ ⁻¹' U
  let M := c30rCornerParamMetric G κ y₁ y₂
  let R := c30rCornerPhysicalRoom G κ y₁ y₂ L p U
  let x := fun w:C30RCornerParameter=>w.2.2 1
  have xc : ContDiff ℝ ∞ x :=
    (show SpaceTimeModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix4=>ℝ) 1).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have Ao : IsOpen A := oU.preimage (c30r_corner_regular_event_and_frame_are_smooth κ y₁ y₂).1.continuous
  have ms := c30r_desingularized_real_metric_is_jointly_smooth_through_scale_zero G κ y₁ y₂ U A reg (fun _ h=>h)
  have ds := actualMatrix_det_contDiffOn A M ms
  let V := {w | w∈A ∧ 0<x w ∧ (M w).det<0}
  have Vo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have hw' : w∈A ∧ 0<x w ∧ (M w).det<0 := hw
    obtain ⟨a,r,d⟩ := hw'
    filter_upwards [Ao.mem_nhds a,xc.continuous.continuousAt.eventually (lt_mem_nhds r),
      (ds.continuousOn.continuousAt (Ao.mem_nhds a)).eventually (gt_mem_nhds d)] with q aq rq dq
    exact ⟨aq,rq,dq⟩
  have sub : V⊆A := fun w h=>h.1
  have qs (i j : Ix4) : ContDiffOn ℝ ∞ (fun w=>(M w)⁻¹ i j) V :=
    actualMatrix_inverse_coefficient_contDiffOn V M (fun i j=>(ms i j).mono sub)
      (fun w hw=>(show (M w).det<0 from hw.2.2).ne) i j
  have powS : ContDiffOn ℝ ∞ (fun w:C30RCornerParameter=>(x w)^(p-1)) V := by
    apply (((xc.contDiffOn.log (fun w hw=>(show 0<x w from hw.2.1).ne')).mul (contDiffOn_const (c:=p-1))).exp).congr
    intro w hw; exact Real.rpow_def_of_pos (show 0<x w from hw.2.1) _
  have bS : ContDiffOn ℝ ∞ (c30rCornerParamSlope L p) V :=
    (contDiffOn_const.mul (contDiff_fst.comp contDiff_snd).contDiffOn).mul powS
  have pS : ContDiffOn ℝ ∞ (c30rCornerParamPressure G κ y₁ y₂ L p) V :=
    ((qs 0 0).neg.add ((contDiffOn_const.mul (qs 0 1)).mul bS)).sub ((qs 1 1).mul (bS.pow 2))
  have Ro : IsOpen R := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have v : w∈V := ⟨hw.1,hw.2.1,hw.2.2.1⟩
    have pos : 0<c30rCornerParamPressure G κ y₁ y₂ L p w := hw.2.2.2
    filter_upwards [Vo.mem_nhds v,(pS.continuousOn.continuousAt (Vo.mem_nhds v)).eventually
      (lt_mem_nhds pos)] with q hq hP
    exact ⟨hq.1,hq.2.1,hq.2.2,hP⟩
  exact ⟨Ro,(c30r_desingularized_real_graph_pressure_flux_and_curvature_are_smooth_at_zero_scale
    G κ y₁ y₂ L p U R Ro reg (fun _ h=>h.1) (fun _ h=>h.2.1)
      (fun _ h=>h.2.2.1) (fun _ h=>h.2.2.2)).2.2⟩

theorem c30r_original_zero_section_trace_places_its_whole_spacelike_scaled_profile_in_this_room
    (G : C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ y₁ y₂ L p a C : ℝ)
    (h : Matrix (Fin 2) (Fin 2) ℝ)
    (U : Set C30RCornerCoord) (base : ![0,0,y₁,y₂]∈U)
    (trace : G ![0,0,y₁,y₂]=c30rRindlerCov C 1 1 h)
    (c : 0<C) (k : 0<κ) (hd : 0<h.det) (z : SpaceTimeModel) (r : 0<z 1)
    (sp : 0<1-(κ*L*p*a)^2*(z 1)^(2*p)) :
    (0,a,z)∈c30rCornerPhysicalRoom G κ y₁ y₂ L p U := by
  let w : C30RCornerParameter := (0,a,z)
  have m : c30rCornerParamMetric G κ y₁ y₂ w=c30rRindlerCov C κ (z 1) h :=
    c30r_zero_scale_of_true_regular_metric_is_the_Rindler_tensor G κ y₁ y₂ C h trace _
  refine ⟨?_,r,?_,?_⟩
  · simpa [c30rCornerRegEvent,c30rCornerScaledMap] using base
  · change (c30rCornerParamMetric G κ y₁ y₂ w).det<0
    rw [m,c30r_Rindler_determinant_read_of_original_normal_and_screen]
    exact neg_neg_of_pos (by positivity)
  let b := c30rCornerParamSlope L p w
  obtain ⟨u,_,v⟩ := c30r_Rindler_slope_and_spacelike_factor κ L p (z 1) r
  have B : (κ*(z 1)*b)^2=(κ*L*p*a)^2*(z 1)^(2*p) := by
    change (κ*z 1*(-(L*p)*a*(z 1)^(p-1)))^2=_
    rw [show κ*z 1*(-(L*p)*a*(z 1)^(p-1))= -(κ*L*p*a)*(z 1*(z 1)^(p-1)) by ring,u,mul_pow,neg_sq,v]
  have P : c30rCornerParamPressure G κ y₁ y₂ L p w=(1-(κ*(z 1)*b)^2)/(C*(κ*z 1)^2) := by
    obtain ⟨tt,rr⟩ := c30r_Rindler_two_inverse_columns C κ (z 1) h c k r hd
    unfold c30rCornerParamPressure
    rw [m]; change _- _*b^2=_
    simp [tt,rr] <;> field_simp [c.ne',k.ne',r.ne'] <;> ring
  change 0<c30rCornerParamPressure G κ y₁ y₂ L p w
  rw [P,B]
  exact div_pos sp (by positivity)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_same_smooth_regular_wedge_produces_its_own_open_graph_room
#print axioms EMClassification.Tod4.c30r_original_zero_section_trace_places_its_whole_spacelike_scaled_profile_in_this_room
