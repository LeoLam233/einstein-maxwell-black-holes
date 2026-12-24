import integration_tod3.RestActualSpatialSectionPhysicalSign
import GEODESIC_ACTUAL_CHART_CONE_R2

/-! Orient the material section by its genuine future observer, not by the
possibly tangent stationary field. The observer is only continuous; this is
all the determinant sign needs. Every angular/spatial/ambient transition below
is the true derivative of the same written section map. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {A : ActualSpatialMetricAtlas Y} {ι : Y→M}

def RestActualSpatialSectionCoordinates.futureFrameAt
    (P : RestActualSpatialSectionCoordinates A ι H.outside) (p : Y) (z : SpaceModel) :
    Matrix Ix4 Ix4 ℝ :=
  restMassActualSectionFrame (writtenTime H.timeDirection (P.anchor p) (P.read p z)) (fderiv ℝ (P.read p) z)

def RestActualSpatialSectionCoordinates.futurePhysicalSign
    (P : RestActualSpatialSectionCoordinates A ι H.outside) (o : ActualOrientationOn H.outside)
    (p : Y) (z : SpaceModel) : ℝ :=
  o.sign (P.anchor p) (P.read p z) * restMassActualDetOrientation (P.futureFrameAt p z).det

theorem RestActualSpatialSectionCoordinates.futureFrameAt_continuous
    (P : RestActualSpatialSectionCoordinates A ι H.outside) (p : Y) (i j : Ix4) :
    ContinuousOn (fun z=>P.futureFrameAt p z i j) (A.chart p).target := by
  let U := (A.chart p).target
  let F := P.read p
  have hF : ContDiffOn ℝ ∞ F U := P.smooth p
  have D : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hF.fderiv_of_isOpen (A.chart p).open_target (by simp)
  refine Fin.cases ?_ (fun j=>?_) j
  · have W:ContinuousOn (writtenTime H.timeDirection (P.anchor p)) (extChartAt STModel (P.anchor p)).target:=H.direction_continuous (P.anchor p)
    exact (axisRead i).continuous.comp_continuousOn (W.comp hF.continuousOn (fun _ hz=>(P.read_mem hz).1))
  · exact ((axisRead i).contDiff.comp_contDiffOn (D.clm_apply contDiffOn_const)).continuousOn

theorem RestActualSpatialSectionCoordinates.futurePhysicalSign_local
    (P : RestActualSpatialSectionCoordinates A ι H.outside) (o : ActualOrientationOn H.outside)
    (p : Y) (z : SpaceModel) (hz : z∈(A.chart p).target) (det : (P.futureFrameAt p z).det≠0) :
    P.futurePhysicalSign o p=ᶠ[𝓝 z](fun _=>P.futurePhysicalSign o p z) := by
  have F : ContinuousAt (P.read p) z := ((P.smooth p).continuousOn z hz).continuousAt
    ((A.chart p).open_target.mem_nhds hz)
  have a := (F.tendsto.eventually (orientationSign_germ H.actualOutside_isOpen o (P.anchor p) (P.read p z)
    (P.read_mem hz).1 (P.read_mem hz).2))
  have detC:Continuous (fun m:Matrix Ix4 Ix4 ℝ=>m.det):=continuous_id.matrix_det
  have mC:ContinuousAt (P.futureFrameAt p) z:=continuousAt_pi.2 (fun i=>continuousAt_pi.2 (fun j=>
    ((P.futureFrameAt_continuous p i j) z hz).continuousAt ((A.chart p).open_target.mem_nhds hz)))
  have cD:ContinuousAt (fun w=>(P.futureFrameAt p w).det) z:=detC.continuousAt.comp mC
  have b := rest_mass_actual_det_orientation_locally_constant _ z cD det
  filter_upwards [a,b] with w Aw Bw
  exact congrArg₂ (· * ·) Aw Bw

theorem RestActualSpatialSectionCoordinates.futurePhysicalSign_overlap
    (P : RestActualSpatialSectionCoordinates A ι H.outside) (o : ActualOrientationOn H.outside)
    (p q x : Y) (hx : x∈(A.chart p).source∩(A.chart q).source) :
    let J := actualSpatialJacobian (A.transition p q) (A.chart p x)
    P.futurePhysicalSign o p (A.chart p x)*J.det=P.futurePhysicalSign o q (A.chart q x)*|J.det| := by
  let y := A.chart p x
  let z := A.chart q x
  let v := ι x
  let pp := P.anchor p
  let pq := P.anchor q
  let ep := extChartAt STModel pp
  let eq := extChartAt STModel pq
  let K := actualTransitionJacobian pp pq v
  let K' := actualTransitionJacobian pq pp v
  let Km := writtenCoordMatrix K
  let L := fderiv ℝ (A.transition p q) y
  let J := actualSpatialJacobian (A.transition p q) y
  let Yp := P.read p y
  let Yq := P.read q z
  let vp := writtenTime H.timeDirection pp Yp
  let vq := writtenTime H.timeDirection pq Yq
  let U := fderiv ℝ (P.read p) y
  let V := fderiv ℝ (P.read q) z
  have yP : Yp=ep v := P.read_on_source hx.1
  have yQ : Yq=eq v := P.read_on_source hx.2
  have eP := P.ambient p x hx.1
  have eQ := P.ambient q x hx.2
  have vD : v∈H.outside := P.image (mem_univ x)
  have G₀ : K vp=vq := by
    have Kp : vp=mfderiv STModel 𝓘(ℝ,SpaceTimeModel) ep v (H.timeDirection v) := by
      change writtenTime H.timeDirection pp Yp=_
      rw [yP];change mfderiv STModel STModel ep (ep.symm (ep v)) (H.timeDirection (ep.symm (ep v)))=_
      rw [ep.left_inv eP]
    have Kq : vq=mfderiv STModel 𝓘(ℝ,SpaceTimeModel) eq v (H.timeDirection v) := by
      change writtenTime H.timeDirection pq Yq=_
      rw [yQ];change mfderiv STModel STModel eq (eq.symm (eq v)) (H.timeDirection (eq.symm (eq v)))=_
      rw [eq.left_inv eQ]
    rw [Kp,Kq]
    have T := actualTransitionJacobian_eval eP eQ (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) ep v (H.timeDirection v))
    change K (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) ep v (H.timeDirection v))=
      mfderiv STModel 𝓘(ℝ,SpaceTimeModel) eq v
        (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel ep.symm (ep v)
          (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) ep v (H.timeDirection v))) at T
    rw [physicalTangent_chart_right_inverse_at_source pp v eP (H.timeDirection v)] at T
    exact T
  have C := P.true_overlap_chain p q x hx
  change U=((fderiv ℝ (ep ∘ eq.symm) Yq).comp V).comp L at C
  rw [yQ] at C
  have C' : U=(K'.comp V).comp L := C
  have inverse : K.comp K'=ContinuousLinearMap.id ℝ SpaceTimeModel := by
    change (actualTransitionJacobian pp pq v).comp (actualTransitionJacobian pq pp v)=_
    rw [actualTransitionJacobian_comp eQ eP eQ,actualTransitionJacobian_self eQ]
  have G₁ (u : SpaceModel) : K (U u)=V (L u) := by
    rw [C']
    exact congrArg (fun N : SpaceTimeModel→L[ℝ]SpaceTimeModel=>N (V (L u))) inverse
  have mat (u : SpaceTimeModel) (a : Ix4) :
      (∑ b : Ix4,Km a b*u b)=K u a := by
    let R := (axisRead a).comp K
    have S := congrArg R (sum_smul_eAxis u)
    simp only [map_sum,map_smul,smul_eq_mul] at S
    change (∑ b : Ix4,u b*K (eAxis b) a)=K u a at S
    exact (Finset.sum_congr rfl (fun b _=>mul_comm (K (eAxis b) a) (u b))).trans S
  have hL (i : Ix3) : L (endUnitAxis i)=∑ a : Ix3,J a i • endUnitAxis a := by
    change L (endUnitAxis i)=∑ a : Ix3,actualSpatialTransferMatrix L a i • endUnitAxis a
    simp only [actual_spatial_transfer_axis]
    exact (sum_smul_endUnitAxis (L (endUnitAxis i))).symm
  have frame : Km*P.futureFrameAt p y=P.futureFrameAt q z*restMassActualSpatialBlockExtended J := by
    apply rest_mass_actual_section_frame_transition Km J vp vq U V
    · intro a
      exact (mat vp a).trans (congrArg (fun v : SpaceTimeModel=>v a) G₀)
    · intro a i
      rw [mat,G₁,hL]
      let R := (axisRead a).comp V
      change R (∑ j : Ix3,J j i • endUnitAxis j)=∑ j : Ix3,R (endUnitAxis j)*J j i
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _=>by rw [map_smul,smul_eq_mul,mul_comm])
  have hA := o.sign_unit pp Yp (P.read_mem ((A.chart p).map_source hx.1)).1
    (P.read_mem ((A.chart p).map_source hx.1)).2
  have hB := o.sign_unit pq Yq (P.read_mem ((A.chart q).map_source hx.2)).1
    (P.read_mem ((A.chart q).map_source hx.2)).2
  have hp : 0<o.sign pp Yp*o.sign pq Yq*Km.det := by
    rw [yP,yQ]
    exact o.transitions pp pq v vD eP eQ
  have k0 : Km.det≠0 := by
    intro h
    rw [h,mul_zero] at hp
    exact lt_irrefl _ hp
  have N : J.det≠0 := by
    intro no
    have S := A.metricTransition p q x hx
    have Hread : A.transition p q y=z := A.transition_reads hx.1
    change A.metric p y=J.transpose*A.metric q (A.transition p q y)*J at S
    rw [Hread] at S
    have P := congrArg Matrix.det S
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,no,zero_mul,zero_mul] at P
    exact (A.metricPositive p y ((A.chart p).map_source hx.1)).ne' P
  exact rest_mass_actual_spatial_sign_change_from_same_stationary_column Km (P.futureFrameAt p y) (P.futureFrameAt q z) J
    frame (o.sign pp Yp) (o.sign pq Yq) (rest_mass_actual_orientation_cocycle_mul_abs hA hB hp) k0 N

#print axioms RestActualSpatialSectionCoordinates.futureFrameAt_continuous
#print axioms RestActualSpatialSectionCoordinates.futurePhysicalSign_local
#print axioms RestActualSpatialSectionCoordinates.futurePhysicalSign_overlap
end
end EMClassification.Tod3.RestHarmonic
