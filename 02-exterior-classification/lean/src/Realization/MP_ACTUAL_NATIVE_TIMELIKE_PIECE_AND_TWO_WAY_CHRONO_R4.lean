import TOD2_REALIZATION_MP_ACTUAL_TIMELIKE_COMMUNICATION_CHORDS_R4
import TOD2_REALIZATION_MP_ACTUAL_ONE_LINE_AVOIDS_ALL_ORIGINAL_CENTERS
import TOD2_REALIZATION_MP_ACTUAL_POSITIVE_Q_CARTESIAN_CLOCK_MAP_R4
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_GLOBAL_HYPERBOLICITY_R10

/-! One actual native timelike piece along each of the old Cartesian
chords. The tangent is the true manifold derivative of that very
chord; its clock can be anchored at either original endpoint. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace Filter ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_native_chord_affine_clock_is_physical_timelike_piece
    (P:MPCenters k) (a b:Spatial)
    (away:∀s:ℝ,∀i:Fin k,a+s • (b-a)≠P.center i)
    (C τ α:ℝ)
    (clock:∀s∈Icc (0:ℝ) 1,∀t:ℝ,
      let y:P.Exterior:=⟨a+s • (b-a),away s⟩
      P.metric (t,y) (C,b-a) (C,b-a)<0 ∧ P.metric (t,y) (C,b-a) (1,0)<0) :
    ∃f:ℝ→P.actualMPExteriorOpen,
      (∀s:ℝ,axisRead 0 (f s).val=τ+(s-α)*C ∧
        normMPNativeSpatialProjection (f s).val=a+s • (b-a)) ∧
      TimelikePiece P.actualMPManifoldExteriorMetric P.actualMPManifoldExteriorObserver (f 0) (f 1) := by
  let U:=P.actualMPExteriorOpen
  let v:=mpActualCartesianAssemblyCLM (C,b-a)
  let z₀:=mpActualCartesianAssemblyCLM (τ-α*C,a)
  let z:=fun s:ℝ=>z₀+s • v
  have word (s:ℝ) : z s=actualMPAssembleCartesian (τ+(s-α)*C,a+s • (b-a)) := by
    calc
      _ = mpActualCartesianAssemblyCLM ((τ-α*C,a)+s • (C,b-a)) := by
        simp only [z,z₀,v,map_add,map_smul]
      _ = mpActualCartesianAssemblyCLM (τ+(s-α)*C,a+s • (b-a)) := by
        congr 1
        apply Prod.ext
        · change τ-α*C+s*C=τ+(s-α)*C
          ring
        · rfl
      _ = _ := mp_actual_cartesian_assembly_CLM_exact _
  have R (s:ℝ) : axisRead 0 (z s)=τ+(s-α)*C∧normMPNativeSpatialProjection (z s)=a+s • (b-a) := by
    rw [word s]
    exact actual_mp_assemble_cartesian_reads_both_true_coordinates _
  have h (s:ℝ) : z s∈(U:Set E) := by
    change normMPNativeSpatialProjection (z s)∉range P.center
    rw [(R s).2]
    rintro ⟨i,e⟩
    exact away s i e.symm
  let f:ℝ→U:=fun s=>⟨z s,h s⟩
  have zc : Continuous z:=by unfold z;fun_prop
  have fc : Continuous f:=zc.subtype_mk h
  refine ⟨f,R,⟨f,rfl,rfl,fc.continuousOn,?_⟩⟩
  intro s S
  have d : HasDerivAt z v s := by
    simpa only [z,id_eq,one_smul] using ((hasDerivAt_id s).smul_const v).const_add z₀
  have D : MDifferentiableAt RModel STModel z s:=d.differentiableAt.mdifferentiableAt
  let p:=f s
  let e:=extChartAt STModel p
  have ez : e p=z s:=actual_euclidean_open_subtype_forward_reads_the_original_value U p p
  have zt : z s∈e.target := ez ▸ e.map_source (mem_extChartAt_source (I:=STModel) p)
  have J := mdifferentiableWithinAt_extChartAt_symm (I:=STModel) (x:=p) zt
  rw [show Set.range STModel=Set.univ from by simp [STModel],mdifferentiableWithinAt_univ] at J
  have Eq : f =ᶠ[𝓝 s] e.symm∘z :=
    (zc.continuousAt.eventually ((isOpen_extChartAt_target p).mem_nhds zt)).mono
      (fun t T=>Subtype.ext (actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns
        U p (z t) T v).1.symm)
  have dz : (show E from mfderiv RModel STModel z s (show TangentSpace RModel s from (1:ℝ)))=v := by
    rw [mfderiv_eq_fderiv,d.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ v
  have df : MDifferentiableAt RModel STModel f s:=(J.comp s D).congr_of_eventuallyEq Eq
  have I : MDifferentiableAt STModel STModel (Subtype.val:U→E) (f s) :=
    (contMDiff_subtype_val (I:=STModel) (n:=∞) (U:=U)).contMDiffAt.mdifferentiableAt (by simp)
  have Vf : (show E from velocity f s)=v := by
    have Q := mfderiv_comp_apply s I df (show TangentSpace RModel s from (1:ℝ))
    have Q' : (show E from mfderiv RModel STModel z s (show TangentSpace RModel s from (1:ℝ))) =
        (show E from mfderiv STModel STModel (Subtype.val:U→E) (f s) (velocity f s)) := Q
    exact (actual_euclidean_open_subtype_inclusion_derivative_is_true_identity U (f s) (velocity f s)).symm.trans (Q'.symm.trans dz)
  refine ⟨df,?_⟩
  have V : axisRead 0 v=C∧normMPNativeSpatialProjection v=b-a := by
    unfold v
    rw [mp_actual_cartesian_assembly_CLM_exact]
    exact actual_mp_assemble_cartesian_reads_both_true_coordinates _
  have e₀ : actualMPAssembleCartesian ((1:ℝ),(0:Spatial))=eAxis 0 := by
    simp [actualMPAssembleCartesian]
  have T : axisRead 0 (eAxis 0)=1∧normMPNativeSpatialProjection (eAxis 0)=0 :=
    e₀ ▸ actual_mp_assemble_cartesian_reads_both_true_coordinates ((1:ℝ),(0:Spatial))
  have F₁ := P.actual_mp_manifold_ext_metric_bilinear (f s) (velocity f s) (velocity f s)
  have F₂ := P.actual_mp_manifold_ext_metric_bilinear (f s) (velocity f s) (P.actualMPManifoldExteriorObserver (f s))
  change P.actualMPManifoldExteriorMetric (f s) (velocity f s) (velocity f s)<0 ∧
    P.actualMPManifoldExteriorMetric (f s) (velocity f s) (P.actualMPManifoldExteriorObserver (f s))<0
  rw [F₁,F₂]
  have Y : (⟨normMPNativeSpatialProjection (f s).val,P.actual_mp_exterior_in_original_spatial_model (f s)⟩:P.Exterior)=
      ⟨a+s • (b-a),away s⟩ := Subtype.ext (R s).2
  change P.metric (axisRead 0 (f s).val,_) (axisRead 0 (velocity f s),normMPNativeSpatialProjection (velocity f s))
          (axisRead 0 (velocity f s),normMPNativeSpatialProjection (velocity f s))<0 ∧
    P.metric (axisRead 0 (f s).val,_) (axisRead 0 (velocity f s),normMPNativeSpatialProjection (velocity f s))
          (axisRead 0 (eAxis 0),normMPNativeSpatialProjection (eAxis 0))<0
  have Va : axisRead 0 (velocity f s)=C := (congrArg (fun w:E=>axisRead 0 w) Vf).trans V.1
  have Vb : normMPNativeSpatialProjection (velocity f s)=b-a :=
    (congrArg (fun w:E=>normMPNativeSpatialProjection w) Vf).trans V.2
  rw [Va,Vb,T.1,T.2,Y]
  exact clock s ⟨S.1.le,S.2.le⟩ (axisRead 0 (f s).val)

theorem mp_actual_native_every_point_communicates_both_ways_with_each_far_tail
    (P:MPCenters k) (R:ℝ) (x:P.actualMPExteriorOpen) :
    let A:Set P.actualMPExteriorOpen:={z|R<‖normMPNativeSpatialProjection z.val‖}
    x∈chronoPast P.actualMPManifoldExteriorMetric P.actualMPManifoldExteriorObserver A ∧
    x∈chronoFuture P.actualMPManifoldExteriorMetric P.actualMPManifoldExteriorObserver A := by
  intro A
  let a:=normMPNativeSpatialProjection x.val
  let τ:=axisRead 0 x.val
  let y:P.Exterior:=⟨a,P.actual_mp_exterior_in_original_spatial_model x⟩
  obtain ⟨b,bR,away⟩:=norm_mp_actual_original_cartesian_ray_to_any_far_tail P y R
  obtain ⟨C,_,H⟩:=norm_mp_original_one_chord_has_a_single_timelike_clock P a b away
  have align (s:ℝ):b+s • (a-b)=a+(1-s) • (b-a) := by
    funext j
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have away' (s:ℝ) (i:Fin k):b+s • (a-b)≠P.center i := by
    rw [align s]
    exact away (1-s) i
  have Hrev (s:ℝ) (S:s∈Icc (0:ℝ) 1) (t:ℝ) :
      let y:P.Exterior:=⟨b+s • (a-b),away' s⟩
      P.metric (t,y) (C,a-b) (C,a-b)<0∧P.metric (t,y) (C,a-b) (1,0)<0 := by
    dsimp only
    rw [show (⟨b+s • (a-b),away' s⟩:P.Exterior)=⟨a+(1-s) • (b-a),away (1-s)⟩ from Subtype.ext (align s)]
    exact (H (1-s) ⟨sub_nonneg.mpr S.2,sub_le_self _ S.1⟩ t).2
  obtain ⟨f,F,Hf⟩:=P.mp_actual_native_chord_affine_clock_is_physical_timelike_piece a b away C τ 0
    (fun s S t=>(H s S t).1)
  obtain ⟨g,G,Hg⟩:=P.mp_actual_native_chord_affine_clock_is_physical_timelike_piece b a away' C τ 1 Hrev
  have p (z:P.actualMPExteriorOpen) (h₀:axisRead 0 z.val=τ) (h₁:normMPNativeSpatialProjection z.val=a) : z=x := by
    apply Subtype.ext
    rw [←actual_mp_assemble_cartesian_recovers_same_original_point z.val,h₀,h₁]
    exact actual_mp_assemble_cartesian_recovers_same_original_point x.val
  have f₀:f 0=x:=p _ (by simpa using (F 0).1) (by simpa using (F 0).2)
  have g₁:g 1=x:=p _ (by simpa using (G 1).1) (by simpa using (G 1).2)
  have Nabs : |b 0|≤‖b‖:=by simpa only [Real.norm_eq_abs] using norm_le_pi_norm b 0
  have N : R<‖b‖ := bR.trans_le ((le_abs_self (b 0)).trans Nabs)
  have f₁:f 1∈A := by
    change R<‖normMPNativeSpatialProjection (f 1).val‖
    rwa [(F 1).2,one_smul,show a+(b-a)=b by abel]
  have g₀:g 0∈A := by
    change R<‖normMPNativeSpatialProjection (g 0).val‖
    rwa [(G 0).2,zero_smul,add_zero]
  exact ⟨⟨f 1,f₁,f₀ ▸ Relation.TransGen.single Hf⟩,⟨g 0,g₀,g₁ ▸ Relation.TransGen.single Hg⟩⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_native_chord_affine_clock_is_physical_timelike_piece
#print axioms EMClassification.MPCenters.mp_actual_native_every_point_communicates_both_ways_with_each_far_tail
