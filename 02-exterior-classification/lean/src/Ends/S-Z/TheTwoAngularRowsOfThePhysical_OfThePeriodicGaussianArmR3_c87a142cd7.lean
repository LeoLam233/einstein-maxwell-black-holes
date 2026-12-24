import TOD2_FORWARD_KN_ACTUAL_ON_ANY_ORIGINAL_ORDINARY_HORIZON_SECTION_EVERY_PHYSICAL_NULL_TANGENT_ANNIHILATES_THE_ORIGINAL_MAXWELL_TWO_FORM_AND_ITS_TRUE_LOCAL_HODGE_ON_ALL_SECTION_TANGENTS_M103
import TOD2_CORNER_GNC_ACTUAL_TRUE_RADIAL_ROW_FROM_SAME_ARCS_R2
import integration_tod3.RestActualNativeSpacetimeTensorPull
open Set Filter Function Topology
open scoped Manifold ContDiff Topology
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The zero-radius restriction has the native differential, not the
differential of a putative completion of the missing bifurcation locus.
The statement applies verbatim to the past ordinary sheet by taking
Q=H.horizonTimeReverse, whose metric and Faraday field are unchanged. -/
theorem the_actual_original_ordinary_logarithmic_zero_sheet_reads_zero_in_both_angular_slots_of_its_native_Faraday_field_and_its_physical_dual
    (Q:ClassificationInput (M:=M) (S:=S))(Y:SpaceTimeModel→M)(W:Set SpaceTimeModel)(wo:IsOpen W)
    (smooth:∀z∈W,ContMDiffAt STModel STModel ∞ Y z)
    (ordinary:∀z∈W,axisRead 1 z=0→Y z∈Q.Hplus):
    let g:=restMassActualNativeSpacetimeTensorPull Y Q.g;let F:=restMassActualNativeSpacetimeTensorPull Y Q.F
    (∀z∈W,axisRead 1 z=0→g z 0 0=0)→
    ∀z∈W,axisRead 1 z=0→∀i:Ix4,i≠1→
        F z 0 i=0 ∧ actualOrientedDual (horizon_local_chart_orientation (Y z)) Q.g Q.F (Y z)
          (mfderiv STModel STModel Y z (eAxis 0)) (mfderiv STModel STModel Y z (eAxis i))=0:=by
  intro g F null z hz zr i ir
  let L:SpaceTimeModel→L[ℝ]SpaceTimeModel:=(ContinuousLinearMap.id ℝ SpaceTimeModel)-(axisRead 1).smulRight (eAxis 1)
  let B:=Y ∘ L
  have form(x:SpaceTimeModel):L x=gncActualRadialFoot x:=rfl
  have fixed:L z=z:=by change z-axisRead 1 z • eAxis 1=z;rw [zr,zero_smul,sub_zero]
  have hit:B z=Y z:=congrArg Y fixed
  have keep(j:Ix4)(hj:j≠1):L (eAxis j)=eAxis j:=by
    change eAxis j-axisRead 1 (eAxis j) • eAxis 1=eAxis j
    have rr:axisRead 1 (eAxis j)=0:=by simp [axisRead,eAxis,Ne.symm hj]
    rw [rr,zero_smul,sub_zero]
  have land:∀ᶠ x in 𝓝 z,L x∈W:=L.continuous.continuousAt.preimage_mem_nhds (wo.mem_nhds (fixed.symm ▸ hz))
  have face:∀ᶠ x in 𝓝 z,B x∈Q.HplusClosed:=by
    filter_upwards [land] with x hx
    exact (ordinary (L x) hx (gnc_actual_radial_foot_same_sheet x).1).1
  have ld:MDifferentiableAt STModel STModel L z:=mdifferentiableAt_iff_differentiableAt.mpr L.differentiableAt
  have yy:MDifferentiableAt STModel STModel Y (L z):=by rw [fixed];exact (smooth z hz).mdifferentiableAt (by decide)
  have D:=mfderiv_comp z yy ld
  have dl : mfderiv STModel STModel L z = L := by
    rw [mfderiv_eq_fderiv]
    exact L.fderiv
  rw [dl,fixed] at D
  let BX : SpaceTimeModel →L[ℝ] SpaceTimeModel := mfderiv STModel STModel B z
  let YX : SpaceTimeModel →L[ℝ] SpaceTimeModel := mfderiv STModel STModel Y z
  have col(j:Ix4)(hj:j≠1):BX (eAxis j)=YX (eAxis j):=by
    have v : BX (eAxis j)=YX (L (eAxis j)) :=
      congrArg (fun m:SpaceTimeModel→L[ℝ]SpaceTimeModel=>m (eAxis j)) D
    exact v.trans (congrArg YX (keep j hj))
  have tr (V:M→SpaceTimeModel→SpaceTimeModel→ℝ)(j:Ix4)(hj:j≠1):
      V (B z) (BX (eAxis 0)) (BX (eAxis j))=V (Y z) (YX (eAxis 0)) (YX (eAxis j)):=by
    calc _ = V (Y z) (BX (eAxis 0)) (BX (eAxis j)) :=
           congrArg (fun p:M=>V p (BX (eAxis 0)) (BX (eAxis j))) hit
         _ = _ := congrArg₂ (V (Y z)) (col 0 (by decide)) (col j hj)
  have nd:Q.g (B z) (mfderiv STModel STModel B z (eAxis 0)) (mfderiv STModel STModel B z (eAxis 0))=0:=
    (tr (fun p u v=>Q.g p u v) 0 (by decide)).trans (null z hz zr)
  have price:=Q.kn_actual_every_smooth_parametrization_of_the_real_ordinary_future_sheet_reads_its_two_original_Maxwell_contractions_as_zero_against_any_single_null_column_without_a_separate_screen_or_an_input_Ricci_row B z (eAxis 0) (hit.symm ▸ ordinary z hz zr) (yy.comp z ld) face nd (eAxis i)
  exact ⟨(tr (fun p u v=>Q.F p u v) i ir).symm.trans price.1,
    (tr (fun p u v=>actualOrientedDual (horizon_local_chart_orientation p) Q.g Q.F p u v) i ir).symm.trans price.2⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_original_ordinary_logarithmic_zero_sheet_reads_zero_in_both_angular_slots_of_its_native_Faraday_field_and_its_physical_dual
