import C30RSeatEndsTransferReferenceSign
import integration_tod3.RestActualNativeSectionFrameRank
import integration_tod3.RestActualNativeSectionSignLocal
import Mathlib.Topology.Order.IntermediateValue

/-! The sign below uses the actual ambient sign at the physical event, not a
fixed spacetime chart along the generally long path from the time graph to
the reference cut. Nor does it insert T in the first column: the ordinary
Gaussian time column follows the null material and the mixed column is the
boost. The angular and radial columns belong to the same immersion. -/
namespace EMClassification.C30RSeatEnds
open EMClassification Set Filter Function Matrix Tod4 Tod3.RestHarmonic Tod3.ChartCovariance
  Tod3.StationaryRicci Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators Matrix
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def originalEndImmersionAmbientFrame (j : SpaceTimeModel → M)
    (a : M) (z : SpaceTimeModel) : Matrix Ix4 Ix4 ℝ :=
  writtenCoordMatrix (fderiv ℝ ((extChartAt STModel a) ∘ j) z)

def originalEndImmersionFrameSign {H : ClassificationInput (M:=M) (S:=S)}
    (o : ActualOrientationOn H.outside) (j : SpaceTimeModel → M)
    (a : M) (z : SpaceTimeModel) : ℝ :=
  o.sign a (extChartAt STModel a (j z)) *
    restMassActualDetOrientation (originalEndImmersionAmbientFrame j a z).det

private theorem original_end_true_chart_jet
    (j : SpaceTimeModel → M) (a : M) (z : SpaceTimeModel)
    (js : ContMDiffAt NativeSpaceTimeModel STModel ∞ j z)
    (ha : j z ∈ (extChartAt STModel a).source) :
    fderiv ℝ ((extChartAt STModel a) ∘ j) z =
      (mfderiv STModel NativeSpaceTimeModel (extChartAt STModel a) (j z)).comp
        (mfderiv NativeSpaceTimeModel STModel j z) := by
  let e := extChartAt STModel a
  have es : ContMDiffOn STModel NativeSpaceTimeModel ∞ e e.source := by
    simpa only [e,extChartAt_source] using
      (contMDiffOn_extChartAt : ContMDiffOn STModel NativeSpaceTimeModel ∞
        (extChartAt STModel a) (chartAt SpaceTimeModel a).source)
  have ed := (es.contMDiffAt ((isOpen_extChartAt_source a).mem_nhds ha)).mdifferentiableAt (by simp)
  have jd := js.mdifferentiableAt (by simp)
  rw [←mfderiv_eq_fderiv]
  exact (ed.hasMFDerivAt.comp z jd.hasMFDerivAt).mfderiv

private theorem original_end_true_chart_frame_rank
    (j : SpaceTimeModel → M) (a : M) (z : SpaceTimeModel)
    (js : ContMDiffAt NativeSpaceTimeModel STModel ∞ j z)
    (ha : j z ∈ (extChartAt STModel a).source)
    (rank : Injective (mfderiv NativeSpaceTimeModel STModel j z)) :
    (originalEndImmersionAmbientFrame j a z).det ≠ 0 := by
  let e := extChartAt STModel a
  let L := fderiv ℝ (e ∘ j) z
  have inj : Injective L := by
    intro v w eq
    apply rank
    change fderiv ℝ (e ∘ j) z v = fderiv ℝ (e ∘ j) z w at eq
    rw [original_end_true_chart_jet j a z js ha] at eq
    have recovered :=  congrArg (mfderiv NativeSpaceTimeModel STModel e.symm (e (j z))) eq
    change mfderiv NativeSpaceTimeModel STModel e.symm (e (j z))
        (mfderiv STModel NativeSpaceTimeModel e (j z) (mfderiv NativeSpaceTimeModel STModel j z v)) =
      mfderiv NativeSpaceTimeModel STModel e.symm (e (j z))
        (mfderiv STModel NativeSpaceTimeModel e (j z) (mfderiv NativeSpaceTimeModel STModel j z w)) at recovered
    let B := mfderiv NativeSpaceTimeModel STModel j z
    have cancel (v:SpaceTimeModel) : mfderiv NativeSpaceTimeModel STModel e.symm (e (j z))
          (mfderiv STModel NativeSpaceTimeModel e (j z) (B v)) = B v :=
      physicalTangent_chart_right_inverse_at_source a (j z) ha _
    exact (cancel v).symm.trans (recovered.trans (cancel w))
  let D : SpaceTimeModel ≃L[ℝ] SpaceTimeModel :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have C : D.symm.toContinuousLinearMap.comp L = ContinuousLinearMap.id ℝ SpaceTimeModel := by
    apply ContinuousLinearMap.ext
    intro v
    exact D.symm_apply_apply v
  have one := congrArg (fun A : SpaceTimeModel →L[ℝ] SpaceTimeModel => (writtenCoordMatrix A).det) C
  rw [writtenCoordMatrix_mul,Matrix.det_mul,writtenCoordMatrix_id,Matrix.det_one] at one
  intro zero
  change (writtenCoordMatrix L).det = 0 at zero
  rw [zero,mul_zero] at one
  exact zero_ne_one one

theorem the_intrinsic_orientation_of_the_actual_end_immersion_in_two_original_spacetime_charts_at_the_same_event
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (j : SpaceTimeModel → M) (z : SpaceTimeModel) (a b : M)
    (js : ContMDiffAt NativeSpaceTimeModel STModel ∞ j z) (out : j z ∈ H.outside)
    (ha : j z ∈ (extChartAt STModel a).source) (hb : j z ∈ (extChartAt STModel b).source) :
    originalEndImmersionFrameSign o j a z = originalEndImmersionFrameSign o j b z := by
  let K := actualTransitionJacobian a b (j z)
  let J := writtenCoordMatrix K
  let A := originalEndImmersionAmbientFrame j a z
  let B := originalEndImmersionAmbientFrame j b z
  let p := o.sign a (extChartAt STModel a (j z))
  let q := o.sign b (extChartAt STModel b (j z))
  have chain : K.comp (fderiv ℝ (extChartAt STModel a ∘ j) z) =
      fderiv ℝ (extChartAt STModel b ∘ j) z := by
    rw [original_end_true_chart_jet j a z js ha,original_end_true_chart_jet j b z js hb]
    apply ContinuousLinearMap.ext
    intro v
    let w := mfderiv NativeSpaceTimeModel STModel j z v
    let e := extChartAt STModel a
    let f := extChartAt STModel b
    have eq := actualTransitionJacobian_eval ha hb (mfderiv STModel NativeSpaceTimeModel e (j z) w)
    change K (mfderiv STModel NativeSpaceTimeModel e (j z) w) =
      mfderiv STModel NativeSpaceTimeModel f (j z) (mfderiv NativeSpaceTimeModel STModel e.symm (e (j z))
        (mfderiv STModel NativeSpaceTimeModel e (j z) w)) at eq
    rw [physicalTangent_chart_right_inverse_at_source a (j z) ha w] at eq
    exact eq
  have det : J.det * A.det = B.det := by
    have T := congrArg (fun L : SpaceTimeModel →L[ℝ] SpaceTimeModel => (writtenCoordMatrix L).det) chain
    rwa [writtenCoordMatrix_mul,Matrix.det_mul] at T
  have pu : p=1 ∨ p= -1 := o.sign_unit a _ ((extChartAt STModel a).map_source ha)
    (by rwa [(extChartAt STModel a).left_inv ha])
  have qu : q=1 ∨ q= -1 := o.sign_unit b _ ((extChartAt STModel b).map_source hb)
    (by rwa [(extChartAt STModel b).left_inv hb])
  have hp : 0<p*q*J.det := o.transitions a b (j z) out ha hb
  have nz : J.det≠0 := by intro n; rw [n,mul_zero] at hp; exact lt_irrefl _ hp
  have fix : p*restMassActualDetOrientation J.det=q := by
    unfold restMassActualDetOrientation
    rw [←mul_div_assoc,rest_mass_actual_orientation_cocycle_mul_abs pu qu hp,
      mul_div_cancel_right₀ _ (abs_ne_zero.mpr nz)]
  change p*restMassActualDetOrientation A.det=q*restMassActualDetOrientation B.det
  rw [←det,rest_mass_actual_det_orientation_product,←fix]
  have sq := rest_mass_actual_det_orientation_squared nz
  calc
    _ = p*(restMassActualDetOrientation J.det*restMassActualDetOrientation J.det)*
        restMassActualDetOrientation A.det := by rw [sq,mul_one]
    _ = _ := by ring

/-- The domain C can be the actual finite material time interval in a fixed
source angular chart. Its image in spacetime is allowed to pass through
arbitrarily many original ambient charts. The two endpoint frames can be
read at any different genuine source-compatible spacetime anchors. -/
theorem every_connected_part_of_the_real_four_dimensional_end_immersion_has_one_original_oriented_frame_sign_including_its_old_graph_and_its_zero_time_reference_at_full_written_rank
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (j : SpaceTimeModel → M) (O C : Set SpaceTimeModel) (op : IsOpen O) (inc : C ⊆ O)
    (js : ContMDiffOn NativeSpaceTimeModel STModel ∞ j O) (out : MapsTo j O H.outside)
    (connected : IsPreconnected C)
    (rank0 : ∀z∈C,(originalEndImmersionAmbientFrame j (j z) z).det≠0)
    {x y : SpaceTimeModel} (hx : x∈C) (hy : y∈C) (a b : M)
    (ha : j x∈(extChartAt STModel a).source) (hb : j y∈(extChartAt STModel b).source) :
    originalEndImmersionFrameSign o j a x = originalEndImmersionFrameSign o j b y := by
  let s := fun z : SpaceTimeModel => originalEndImmersionFrameSign o j (j z) z
  have atz (z : SpaceTimeModel) (hz : z∈O) :
      ContMDiffAt NativeSpaceTimeModel STModel ∞ j z := (js z hz).contMDiffAt (op.mem_nhds hz)
  have unit (z : SpaceTimeModel) (hz : z∈C) : s z=1 ∨ s z= -1 := by
    let p := j z
    let e := extChartAt STModel p
    let d := (originalEndImmersionAmbientFrame j p z).det
    have nz : d≠0 := rank0 z hz
    have eu : o.sign p (e p)=1 ∨ o.sign p (e p)= -1 := o.sign_unit p _
      (e.map_source (mem_extChartAt_source _)) (by rw [e.left_inv (mem_extChartAt_source _)]; exact out (inc hz))
    have ds : restMassActualDetOrientation d=1 ∨ restMassActualDetOrientation d= -1 := by
      rcases lt_or_gt_of_ne nz with l|r
      · right; simp [restMassActualDetOrientation,abs_of_neg l,nz]
      · left; simp [restMassActualDetOrientation,abs_of_pos r,nz]
    change o.sign p (e p)*restMassActualDetOrientation d=1 ∨ o.sign p (e p)*restMassActualDetOrientation d= -1
    rcases eu with h|h <;> rcases ds with k|k <;> rw [h,k] <;> norm_num
  have sc : ContinuousOn s C := by
    intro z hz
    let p := j z
    let e := extChartAt STModel p
    let V := O ∩ j ⁻¹' e.source
    let f := e ∘ j
    have vo : IsOpen V := js.continuousOn.isOpen_inter_preimage op (isOpen_extChartAt_source p)
    have zv : z∈V := ⟨inc hz,mem_extChartAt_source _⟩
    have es : ContMDiffOn STModel NativeSpaceTimeModel ∞ e e.source := by
      simpa only [e,extChartAt_source] using
        (contMDiffOn_extChartAt : ContMDiffOn STModel NativeSpaceTimeModel ∞
          (extChartAt STModel p) (chartAt SpaceTimeModel p).source)
    have fc : ContDiffOn ℝ ∞ f V := contMDiffOn_iff_contDiffOn.mp (es.comp (js.mono inter_subset_left)
      (fun _ h => h.2))
    have fd := fc.fderiv_of_isOpen vo (m:=∞) (by simp)
    have entries (i k : Ix4) : ContDiffOn ℝ ∞ (fun w=>originalEndImmersionAmbientFrame j p w i k) V :=
      (axisRead i).contDiff.comp_contDiffOn (fd.clm_apply contDiffOn_const)
    have dc := actualMatrix_det_contDiffOn V (originalEndImmersionAmbientFrame j p) entries
    have sign := rest_mass_actual_det_orientation_locally_constant _ z
      (((dc.continuousOn z zv).continuousAt (vo.mem_nhds zv))) (rank0 z hz)
    have co : ∀ᶠ w in 𝓝 z,o.sign p (f w)=o.sign p (f z) :=
      ((fc.continuousOn z zv).continuousAt (vo.mem_nhds zv)).tendsto.eventually
        (orientationSign_germ H.actualOutside_isOpen o p _ (e.map_source zv.2)
          (by change e.symm (e (j z))∈H.outside; rw [e.left_inv zv.2]; exact out zv.1))
    have germ : s =ᶠ[𝓝 z] (fun _=>s z) := by
      filter_upwards [vo.mem_nhds zv,co,sign] with w hw ow sw
      have ch := the_intrinsic_orientation_of_the_actual_end_immersion_in_two_original_spacetime_charts_at_the_same_event
        H o j w (j w) p (atz w hw.1) (out hw.1) (mem_extChartAt_source _) hw.2
      change s w=o.sign p (f w)*restMassActualDetOrientation (originalEndImmersionAmbientFrame j p w).det at ch
      change s w=o.sign p (f z)*restMassActualDetOrientation (originalEndImmersionAmbientFrame j p z).det
      rw [ch,ow]
      exact congrArg (fun t:ℝ=>o.sign p (f z)*t) sw
    exact (continuousAt_const.congr germ.symm).continuousWithinAt
  have nz (u : SpaceTimeModel) (hu : u∈C) : s u≠0 := by rcases unit u hu with l|l <;> rw [l] <;> norm_num
  have eq : s x = s y := by
    rcases unit x hx with l|l <;> rcases unit y hy with m|m
    · exact l.trans m.symm
    · have hit : (0:ℝ) ∈ s '' C := connected.intermediate_value hy hx sc (by constructor <;> linarith)
      obtain ⟨u,hu,z⟩ := hit
      exact False.elim (nz u hu z)
    · have hit : (0:ℝ) ∈ s '' C := connected.intermediate_value hx hy sc (by constructor <;> linarith)
      obtain ⟨u,hu,z⟩ := hit
      exact False.elim (nz u hu z)
    · exact l.trans m.symm
  exact (the_intrinsic_orientation_of_the_actual_end_immersion_in_two_original_spacetime_charts_at_the_same_event
    H o j x a (j x) (atz x (inc hx)) (out (inc hx)) ha (mem_extChartAt_source _)).trans
      (eq.trans (the_intrinsic_orientation_of_the_actual_end_immersion_in_two_original_spacetime_charts_at_the_same_event
        H o j y (j y) b (atz y (inc hy)) (out (inc hy)) (mem_extChartAt_source _) hb))
theorem every_connected_part_of_the_real_four_dimensional_end_immersion_has_one_original_oriented_frame_sign_including_its_old_graph_and_its_zero_time_reference
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (j : SpaceTimeModel → M) (O C : Set SpaceTimeModel) (op : IsOpen O) (inc : C ⊆ O)
    (js : ContMDiffOn NativeSpaceTimeModel STModel ∞ j O) (out : MapsTo j O H.outside)
    (connected : IsPreconnected C)
    (rank : ∀z∈C,Injective (mfderiv NativeSpaceTimeModel STModel j z))
    {x y : SpaceTimeModel} (hx : x∈C) (hy : y∈C) (a b : M)
    (ha : j x∈(extChartAt STModel a).source) (hb : j y∈(extChartAt STModel b).source) :
    originalEndImmersionFrameSign o j a x = originalEndImmersionFrameSign o j b y := by
  apply every_connected_part_of_the_real_four_dimensional_end_immersion_has_one_original_oriented_frame_sign_including_its_old_graph_and_its_zero_time_reference_at_full_written_rank H o j O C op inc js out connected _ hx hy a b ha hb
  intro z hz
  exact original_end_true_chart_frame_rank j (j z) z ((js z (inc hz)).contMDiffAt (op.mem_nhds (inc hz)))
    (mem_extChartAt_source _) (rank z hz)

/-- The true spacetime frame along the whole finite material time string
pays the sign needed by the reference map b, even if the angular part of
the graph map H has critical points. Inputs at the two endpoints are the
cooriented physical section's frame and the actual stationary target frame
in their own ambient charts; no interpolated chart or sign is assumed. -/
theorem the_actual_spacetime_immersion_carries_its_same_section_orientation_to_a_positive_inverse_branch_of_the_zero_time_orbit_reference_across_any_material_time_distance
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (j : SpaceTimeModel → M) (O : Set SpaceTimeModel) (op : IsOpen O)
    (js : ContMDiffOn NativeSpaceTimeModel STModel ∞ j O) (out : MapsTo j O H.outside)
    (y : SpaceModel) (h ζ : ℝ) (m : ℝ→M)
    (W T : SpaceTimeModel) (P V : SpaceModel →L[ℝ] SpaceTimeModel)
    (ℓ μ : SpaceTimeModel →L[ℝ] ℝ) (dh τ : SpaceModel →L[ℝ] ℝ) (J : SpaceModel →L[ℝ] SpaceModel) :
    let z := fun t : ℝ => restTimeWrittenSlice t y
    let a := fun t : ℝ => j (z t)
    let D := fun t : ℝ => fderiv ℝ (extChartAt STModel (m t) ∘ j) (z t)
    let K := fun t : ℝ => D t (eAxis 0)
    let E := fun t : ℝ => (D t).comp restSpatialToSpaceTime
    let σ := fun t : ℝ => o.sign (m t) (extChartAt STModel (m t) (a t))
    (∀t∈uIcc 0 h,z t∈O ∧ Injective (mfderiv NativeSpaceTimeModel STModel j (z t)) ∧ a t∈(extChartAt STModel (m t)).source) →
    0<ℓ W → 0<ζ*ℓ (K h) → Injective P → (∀v,ℓ (P v)=0) →
    (∀v,P v=dh v • K h+E h v) →
    0<μ (K 0) → μ T=ζ*μ (K 0) → (∀v,μ (E 0 v)=0) →
    (∀v,E 0 v=τ v • T+V (J v)) →
    0<σ h*(restMassActualSectionFrame W P).det →
    0<σ 0*(restMassActualSectionFrame T V).det →
    0<(actualSpatialTransferMatrix J).det := by
  intro z a D K E σ source obs side graph kernel slope temporal stationary cut projection src dst
  let d := fun t : ℝ => (originalEndImmersionAmbientFrame j (m t) (z t)).det
  let w := fun t : ℝ => σ t/|d t|
  have mat (t : ℝ) : restMassActualSectionFrame (K t) (E t) = originalEndImmersionAmbientFrame j (m t) (z t) := by
    ext i k
    refine Fin.cases ?_ (fun b=>?_) k
    · rfl
    · change (D t (restSpatialToSpaceTime (endUnitAxis b))) i=(D t (eAxis b.succ)) i
      rw [rest_spatial_to_true_axes]
  have nz (t : ℝ) (ht : t∈uIcc 0 h) : d t≠0 :=
    original_end_true_chart_frame_rank j (m t) (z t) ((js _ (source t ht).1).contMDiffAt
      (op.mem_nhds (source t ht).1)) (source t ht).2.2 (source t ht).2.1
  have unit (t : ℝ) (ht : t∈uIcc 0 h) : σ t≠0 := by
    have u := o.sign_unit (m t) _ ((extChartAt STModel (m t)).map_source (source t ht).2.2)
      (by rw [(extChartAt STModel (m t)).left_inv (source t ht).2.2]; exact out (source t ht).1)
    rcases u with q|q <;> change o.sign (m t) (extChartAt STModel (m t) (a t))≠0 <;> rw [q] <;> norm_num
  have zc : Continuous z := (continuous_id.smul (continuous_const : Continuous (fun _ : ℝ=>eAxis 0))).add continuous_const
  let C := z '' uIcc 0 h
  have image (t : ℝ) (ht : t∈uIcc 0 h) : z t∈C := ⟨t,ht,rfl⟩
  have incl : C⊆O := by rintro _ ⟨t,ht,rfl⟩; exact (source t ht).1
  have rk : ∀u∈C,Injective (mfderiv NativeSpaceTimeModel STModel j u) := by
    rintro _ ⟨t,ht,rfl⟩; exact (source t ht).2.1
  have cp : IsPreconnected C := isPreconnected_uIcc.image _ zc.continuousOn
  have read (t : ℝ) : w t*(restMassActualSectionFrame (K t) (E t)).det =
      originalEndImmersionFrameSign o j (m t) (z t) := by
    rw [mat]
    change (σ t/|d t|)*d t=σ t*(d t/|d t|)
    ring
  have st (t : ℝ) (ht : t∈uIcc 0 h) : w t*(restMassActualSectionFrame (K t) (E t)).det =
      originalEndImmersionFrameSign o j (m 0) (z 0) := by
    rw [read]
    exact every_connected_part_of_the_real_four_dimensional_end_immersion_has_one_original_oriented_frame_sign_including_its_old_graph_and_its_zero_time_reference
      H o j O C op incl js out cp rk (image t ht) (image 0 left_mem_uIcc)
      (m t) (m 0) (source t ht).2.2 (source 0 left_mem_uIcc).2.2
  have ec : Injective (E 0) := by
    have zj := (source 0 left_mem_uIcc).1
    have jd := (js _ zj).contMDiffAt (op.mem_nhds zj)
    have zi := (source 0 left_mem_uIcc).2.1
    have Z := original_end_true_chart_jet j (m 0) (z 0) jd (source 0 left_mem_uIcc).2.2
    intro v u eq
    change D 0 (restSpatialToSpaceTime v) = D 0 (restSpatialToSpaceTime u) at eq
    change fderiv ℝ (extChartAt STModel (m 0) ∘ j) (z 0) _ =
      fderiv ℝ (extChartAt STModel (m 0) ∘ j) (z 0) _ at eq
    rw [Z] at eq
    let e := extChartAt STModel (m 0)
    have back := congrArg (mfderiv NativeSpaceTimeModel STModel e.symm (e (a 0))) eq
    let B := mfderiv NativeSpaceTimeModel STModel j (z 0)
    have cancel(v:SpaceModel) : mfderiv NativeSpaceTimeModel STModel e.symm (e (a 0))
        (mfderiv STModel NativeSpaceTimeModel e (a 0) (B (restSpatialToSpaceTime v))) = B (restSpatialToSpaceTime v) :=
      physicalTangent_chart_right_inverse_at_source (m 0) (a 0) (source 0 left_mem_uIcc).2.2 _
    change mfderiv NativeSpaceTimeModel STModel e.symm (e (a 0))
          (mfderiv STModel NativeSpaceTimeModel e (a 0) (B (restSpatialToSpaceTime v))) =
        mfderiv NativeSpaceTimeModel STModel e.symm (e (a 0))
          (mfderiv STModel NativeSpaceTimeModel e (a 0) (B (restSpatialToSpaceTime u))) at back
    have vv := zi ((cancel v).symm.trans (back.trans (cancel u)))
    ext k
    exact congrArg (fun q : SpaceTimeModel => q k.succ) vv
  apply the_true_positive_future_coorientation_of_the_physical_recut_pays_the_positive_oriented_jacobian_of_its_zero_time_reference_after_any_finite_material_height_and_the_same_past_time_reversal
    h ζ K E W T P V ℓ μ dh τ J w obs side graph kernel slope temporal stationary ec cut projection
  · change 0<(σ h/|d h|)*(restMassActualSectionFrame W P).det
    rw [div_mul_eq_mul_div]
    exact div_pos src (abs_pos.mpr (nz h right_mem_uIcc))
  · change 0<(σ 0/|d 0|)*(restMassActualSectionFrame T V).det
    rw [div_mul_eq_mul_div]
    exact div_pos dst (abs_pos.mpr (nz 0 left_mem_uIcc))
  · exact continuousOn_const.congr st
  · intro t ht
    rw [mat]
    exact mul_ne_zero (div_ne_zero (unit t ht) (abs_ne_zero.mpr (nz t ht))) (nz t ht)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_connected_part_of_the_real_four_dimensional_end_immersion_has_one_original_oriented_frame_sign_including_its_old_graph_and_its_zero_time_reference

#print axioms EMClassification.C30RSeatEnds.the_actual_spacetime_immersion_carries_its_same_section_orientation_to_a_positive_inverse_branch_of_the_zero_time_orbit_reference_across_any_material_time_distance
