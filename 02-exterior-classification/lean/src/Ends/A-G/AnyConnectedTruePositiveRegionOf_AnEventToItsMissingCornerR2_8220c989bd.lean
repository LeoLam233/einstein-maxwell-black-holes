import integration_tod3.RestActualNativeSpacetimeTensorPull
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_SPACETIME_OWNS_SMOOTH_FIXED_SIGN_MAXWELL_AND_KOMAR_COVECTORS_AND_IDENTIFIES_THE_TRUE_ERNST_PRIMITIVE_DERIVATIVES_ON_ITS_OWN_SIDE_M100
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod3.Recovery Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]

def originalMaterialFrameMatrixInRealReceivingChart (X:E→M)(p:M)(x:E): Matrix Ix4 Ix4 ℝ:=
  writtenCoordMatrix ((mfderiv STModel STModel (extChartAt STModel p) (X x)).comp (mfderiv STModel STModel X x))

theorem the_actual_material_frame_matrix_is_the_jacobian_of_the_same_old_receiving_chart
    (X:E→M)(p:M)(x:E)(xs:ContMDiffAt STModel STModel ∞ X x)(xp:X x∈(extChartAt STModel p).source):
    actualChartJacobian (extChartAt STModel p∘X) x=originalMaterialFrameMatrixInRealReceivingChart X p x:=by
  let χ:=extChartAt STModel p
  have χs:ContMDiffAt STModel STModel ∞ χ (X x):=contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using xp)
  have fs:=contMDiffAt_iff_contDiffAt.mp (χs.comp x xs)
  ext i j
  rw [actual_axis_jacobian _ _ (fs.differentiableAt (by simp))]
  have eq:=mfderiv_comp_apply (I:=STModel) (I':=STModel) (I'':=STModel) (g:=χ) (f:=X) x (χs.mdifferentiableAt (by simp)) (xs.mdifferentiableAt (by simp)) (eAxis j)
  rw [mfderiv_eq_fderiv] at eq
  exact congrArg (fun v:E=>v i) eq

private theorem frame_det_change (X:E→M)(p q:M)(x:E)
    (hp:X x∈(extChartAt STModel p).source)(hq:X x∈(extChartAt STModel q).source):
    (originalMaterialFrameMatrixInRealReceivingChart X q x).det=
      orientationTransitionDet p q (X x)*(originalMaterialFrameMatrixInRealReceivingChart X p x).det:=by
  let L:E→L[ℝ]TVec (X x):=mfderiv STModel STModel X x
  let F:M→TVec (X x)→L[ℝ]E:=fun a=>mfderiv STModel STModel (extChartAt STModel a) (X x)
  let K:E→L[ℝ]E:=actualTransitionJacobian p q (X x)
  have eq:(F q).comp L=K.comp ((F p).comp L):=by
    apply ContinuousLinearMap.ext
    intro w
    have hv:=actualTransitionJacobian_eval hp hq (F p (L w))
    change K (F p (L w))=F q (mfderiv STModel STModel (extChartAt STModel p).symm ((extChartAt STModel p) (X x)) (F p (L w))) at hv
    exact (congrArg (F q) (physicalTangent_chart_right_inverse_at_source p (X x) hp (L w))).symm.trans hv.symm
  change (writtenCoordMatrix ((F q).comp L)).det=(writtenCoordMatrix K).det*(writtenCoordMatrix ((F p).comp L)).det
  exact (congrArg (fun m:E→L[ℝ]E=>(writtenCoordMatrix m).det) eq).trans
    ((congrArg Matrix.det (writtenCoordMatrix_mul K ((F p).comp L))).trans (Matrix.det_mul _ _))

/-- The sign of the oriented Jacobian of an actual full frame on one connected
positive region is independent of both the material point and the receiving
ambient chart. In particular the positive region need not lie in a single
ambient spacetime chart. -/
theorem every_true_connected_positive_spacetime_material_writer_has_a_single_original_Hodge_orientation_without_postulating_a_virtual_spacetime_corner
    {Ω:Set M}(o:ActualOrientationOn Ω)(g:MetricField M)(X:E→M)(U:Set E)(uo:IsOpen U)
    (uc:IsPreconnected U)(x₀:E)(x₀u:x₀∈U)(into:MapsTo X U Ω)(xs:ContMDiffOn STModel STModel ∞ X U)
    (nd:∀x∈U,(restMassActualNativeSpacetimeTensorPull X g x).det≠0):
    ∃σ:ℝ,(σ=1 ∨ σ= -1)∧∀x∈U,∀p:M,X x∈(extChartAt STModel p).source→
      0<σ*o.sign p ((extChartAt STModel p) (X x))*(originalMaterialFrameMatrixInRealReceivingChart X p x).det:=by
  classical
  let W:=originalMaterialFrameMatrixInRealReceivingChart X
  let S:=fun (p:M)(x:E)=>o.sign p ((extChartAt STModel p) (X x))
  let D:=fun (p:M)(x:E)=>S p x*(W p x).det
  let H:=fun x:E=>if 0<D (X x) x then (1:ℝ) else -1
  have sd(p:M)(x:E)(hx:x∈U)(hp:X x∈(extChartAt STModel p).source):S p x=1 ∨ S p x= -1:=by
    let χ:=extChartAt STModel p
    apply o.sign_unit p (χ (X x)) (χ.map_source hp)
    change χ.symm (χ (X x))∈Ω
    rw [χ.left_inv hp];exact into hx
  have nonz(p:M)(x:E)(hx:x∈U)(hp:X x∈(extChartAt STModel p).source):(W p x).det≠0:=by
    let f: E→E:=extChartAt STModel p ∘ X
    have m:=rest_mass_actual_native_spacetime_tensor_reads_any_written_ambient X g x p (xs.contMDiffAt (uo.mem_nhds hx)) hp
    change restMassActualNativeSpacetimeTensorPull X g x=(actualChartJacobian f x).transpose*coordTensor g p (f x)*actualChartJacobian f x at m
    have eq:actualChartJacobian f x=W p x:=the_actual_material_frame_matrix_is_the_jacobian_of_the_same_old_receiving_chart X p x (xs.contMDiffAt (uo.mem_nhds hx)) hp
    intro hz
    exact nd x hx (by rw [m,eq,Matrix.det_mul,hz,mul_zero])
  have agree(p q:M)(x:E)(hx:x∈U)(hp:X x∈(extChartAt STModel p).source)(hq:X x∈(extChartAt STModel q).source):
      0<D p x ↔ 0<D q x:=by
    let j:=orientationTransitionDet p q (X x)
    have jp:0<S p x*S q x*j:=o.transitions p q (X x) (into hx) hp hq
    have one:S p x*S p x=1:=by rcases sd p x hx hp with h|h <;> rw[h] <;> norm_num
    have transform:D q x=(S p x*S q x*j)*D p x:=by
      change S q x*(W q x).det=(S p x*S q x*j)*(S p x*(W p x).det)
      rw [frame_det_change X p q x hp hq]
      calc
        _=(S p x*S p x)*(S q x*(j*(W p x).det)):=by rw [one,one_mul]
        _=_:=by ring
    rw [transform];exact (mul_pos_iff_of_pos_left jp).symm
  have nn(p:M)(x:E)(hx:x∈U)(hp:X x∈(extChartAt STModel p).source):D p x≠0:=
    mul_ne_zero (by rcases sd p x hx hp with h|h <;> rw[h] <;> norm_num) (nonz p x hx hp)
  have cont:ContinuousOn H U:=by
    intro x hx
    let p:=X x
    let χ:=extChartAt STModel p
    let f:=χ∘X
    let V:=U∩X ⁻¹' χ.source
    have vo:IsOpen V:=xs.continuousOn.isOpen_inter_preimage uo (isOpen_extChartAt_source p)
    have xv:x∈V:=⟨hx,mem_extChartAt_source p⟩
    have cs:ContMDiffOn STModel STModel ∞ χ χ.source:=by
      simpa only [χ,extChartAt_source] using (contMDiffOn_extChartAt : ContMDiffOn STModel STModel ∞ (extChartAt STModel p) (chartAt E p).source)
    have fc:ContDiffOn ℝ ∞ f V:=contMDiffOn_iff_contDiffOn.mp (cs.comp (xs.mono (fun _ h=>h.1)) (fun _ h=>h.2))
    have oc:ContinuousOn (S p) V:=(o.continuous p).comp fc.continuousOn (fun z h=>⟨χ.map_source h.2,by change χ.symm (χ (X z))∈Ω;rw[χ.left_inv h.2];exact into h.1⟩)
    have dj:ContinuousOn (fun z=>(W p z).det) V:=by
      have di:ContinuousOn (fun z=>(fderiv ℝ f z).det) V:=ContinuousLinearMap.continuous_det.comp_continuousOn (fc.fderiv_of_isOpen vo (m:=0) (by simp)).continuousOn
      refine di.congr fun z hz=>?_
      have jac:=the_actual_material_frame_matrix_is_the_jacobian_of_the_same_old_receiving_chart X p z (xs.contMDiffAt (uo.mem_nhds hz.1)) hz.2
      calc
        (W p z).det=(actualChartJacobian f z).det:=congrArg Matrix.det jac.symm
        _=(fluxTransferMatrix (fderiv ℝ f z)).det:=by
          congr 1;ext i j;rw [actual_axis_jacobian _ _ (((fc z hz).contDiffAt (vo.mem_nhds hz)).differentiableAt (by simp)),fluxTransferMatrix_apply]
        _=_:=fluxTransferMatrix_det _
    have dc:ContinuousAt (D p) x:=(oc.mul dj).continuousAt (vo.mem_nhds xv)
    have eq:H=ᶠ[𝓝 x] (fun _=>H x):=by
      rcases lt_or_gt_of_ne (nn p x hx xv.2) with neg|pos
      · have near:=dc.eventually (gt_mem_nhds neg)
        filter_upwards [vo.mem_nhds xv,near] with z hz hz'
        have hnot:=not_lt_of_ge (le_of_lt hz')
        have other:¬0<D (X z) z:=fun h=>hnot ((agree (X z) p z hz.1 (mem_extChartAt_source _) hz.2).mp h)
        have hxnot:¬0<D (X x) x:=not_lt_of_ge (le_of_lt neg)
        simp only [H,ite_eq_right other,ite_eq_right hxnot]
      · have near:=dc.eventually (lt_mem_nhds pos)
        filter_upwards [vo.mem_nhds xv,near] with z hz hz'
        have other:= (agree (X z) p z hz.1 (mem_extChartAt_source _) hz.2).mpr hz'
        have hxpos:0<D (X x) x:=pos
        simp only [H,ite_eq_left other,ite_eq_left hxpos]
    exact (continuousAt_const.congr_of_eventuallyEq eq).continuousWithinAt
  have unit(x:E):H x=1 ∨ H x= -1:=by dsimp only [H];split <;> simp
  have interval:OrdConnected (H '' U):=(uc.image H cont).ordConnected
  have all(x:E)(hx:x∈U):H x=H x₀:=by
    rcases unit x with a|a <;> rcases unit x₀ with b|b
    · exact a.trans b.symm
    · obtain ⟨z,hz,c⟩:=interval.out (show (-1:ℝ)∈H '' U from ⟨x₀,x₀u,b⟩) (show (1:ℝ)∈H '' U from ⟨x,hx,a⟩) (show (0:ℝ)∈Icc (-1:ℝ) 1 by norm_num)
      rcases unit z with h|h <;> linarith only [h,c]
    · obtain ⟨z,hz,c⟩:=interval.out (show (-1:ℝ)∈H '' U from ⟨x,hx,a⟩) (show (1:ℝ)∈H '' U from ⟨x₀,x₀u,b⟩) (show (0:ℝ)∈Icc (-1:ℝ) 1 by norm_num)
      rcases unit z with h|h <;> linarith only [h,c]
    · exact a.trans b.symm
  refine ⟨H x₀,unit x₀,?_⟩
  intro x hx p hp
  change 0<H x₀*S p x*(W p x).det
  rw [←all x hx,mul_assoc]
  change 0<H x*D p x
  by_cases h:0<D (X x) x
  · simpa [H,h] using (agree (X x) p x hx (mem_extChartAt_source _) hp).mp h
  · have hn:D p x<0:=lt_of_le_of_ne (le_of_not_gt (fun hp'=>h ((agree (X x) p x hx (mem_extChartAt_source _) hp).mpr hp'))) (nn p x hx hp)
    simpa [H,h] using neg_pos.mpr hn
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_material_frame_matrix_is_the_jacobian_of_the_same_old_receiving_chart
#print axioms EMClassification.C30RSeatEnds.every_true_connected_positive_spacetime_material_writer_has_a_single_original_Hodge_orientation_without_postulating_a_virtual_spacetime_corner
