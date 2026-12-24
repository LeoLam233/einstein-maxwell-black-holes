import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_SECOND_JET_OF_A_STATIONARY_RETURN_FIXING_A_REAL_CORNER_SURFACE_GERM_PAYS_THE_COVARIANT_DERIVATIVE_INTERTWINING_OF_ITS_GENUINE_NORMAL_FIELD_R2
import TOD6_OTHER_END_ACTUAL_C30R_A_CONNECTION_PRESERVING_RETURN_FIXING_A_SURFACE_HAS_LOCALLY_CONSTANT_RECIPROCAL_NULL_MULTIPLIERS_WITHOUT_ASSUMING_A_PARALLEL_NORMAL_FRAME_R2
import TOD6_OTHER_END_ACTUAL_C30R_A_TRUE_STATIONARY_RETURN_OF_AN_ACTUAL_FIXED_CORNER_SURFACE_HAS_ZERO_DERIVATIVE_OF_ITS_REGISTERED_POSITIVE_BOOST_AT_EVERY_NATIVE_ANGLE_R3
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

private theorem pull_the_actual_native_connection_through_an_arbitrary_angular_coordinate_change
    {Y Z:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y][NormedAddCommGroup Z][NormedSpace ℝ Z]
    (g:Cov2)(q L:Z→SpaceTimeModel)(P:Y→Z)(y u:Y)
    (dq:DifferentiableAt ℝ q (P y))(dL:DifferentiableAt ℝ L (P y))(dP:DifferentiableAt ℝ P y):
    normCutPullNabla g (q∘P) (L∘P) y u=normCutPullNabla g q L (P y) (fderiv ℝ P y u):=by
  unfold normCutPullNabla
  rw [fderiv_comp y dL dP,fderiv_comp y dq dP]
  rfl

/-- Second-jet covariance for a *moving* corner, with different spacetime charts and
different angular immersions. Only the germ equality at the same true physical translation
is differentiated. -/
private theorem translated_physical_connection_moves_between_two_charted_corner_immersions
    {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y](g h:Cov2)(F:SpaceTimeModel→SpaceTimeModel)
    (j q K L:Y→SpaceTimeModel)(a:Y→ℝ)(y u:Y)
    (js:DifferentiableAt ℝ j y)(ks:DifferentiableAt ℝ K y)(fs:ContDiffAt ℝ (1+1) F (j y))
    (cover:(F∘j)=ᶠ[𝓝 y]q)(conn:ConnectionMap g h F (j y))
    (eq:∀ᶠ z in 𝓝 y,fderiv ℝ F (j z) (K z)=a z • L z):
    normCutPullNabla h q (fun z=>a z • L z) y u=fderiv ℝ F (j y) (normCutPullNabla g j K y u):=by
  let J:=fderiv ℝ F (j y);let v:=fderiv ℝ j y u
  have ds:DifferentiableAt ℝ (fderiv ℝ F) (j y):=fs.fderiv_right_succ.differentiableAt (by simp)
  have df:DifferentiableAt ℝ F (j y):=fs.differentiableAt (by norm_num)
  have f0:F (j y)=q y:=cover.self_of_nhds
  have tangent:J v=fderiv ℝ q y u:=by
    have hD:fderiv ℝ (F∘j) y=fderiv ℝ q y:=cover.fderiv_eq
    rw [fderiv_comp y df js] at hD
    exact congrArg (fun t:Y→L[ℝ]SpaceTimeModel=>t u) hD
  let A:=fun z:Y=>fderiv ℝ F (j z)
  let C:=fun z:Y=>A z (K z)
  have mult:C=ᶠ[𝓝 y]fun z=>a z • L z:=eq
  have dC:fderiv ℝ C y u=J (fderiv ℝ K y u)+fderiv ℝ (fderiv ℝ F) (j y) v (K y):=by
    change fderiv ℝ (fun z=>A z (K z)) y u=_
    have ad:DifferentiableAt ℝ A y:=ds.comp y js
    rw [fderiv_clm_apply ad ks]
    have da:fderiv ℝ A y=(fderiv ℝ (fderiv ℝ F) (j y)).comp (fderiv ℝ j y):=fderiv_comp y ds js
    rw [da];rfl
  have cc:=conn v (K y)
  change fderiv ℝ (fderiv ℝ F) (j y) v (K y)+chartGamma h (F (j y)) (J v) (J (K y))=J (chartGamma g (j y) v (K y)) at cc
  rw [f0,tangent] at cc
  change fderiv ℝ (fun z=>a z • L z) y u+chartGamma h (q y) (fderiv ℝ q y u) (a y • L y)=J (fderiv ℝ K y u+chartGamma g (j y) v (K y))
  rw [←mult.fderiv_eq,dC,←eq.self_of_nhds,J.map_add,add_assoc,cc]

/-- d(log a_s)=eta - P_s^*eta in the actual physical null frames. The source and
target are independent original spacetime charts and angular spaces; in particular P_s
need not be the identity, even at the selected label. -/
theorem ClassificationInput.the_original_stationary_connection_on_the_two_moving_true_normal_frames_gives_the_logarithmic_boost_differential_as_the_source_normal_connection_minus_the_exact_angular_pullback_of_the_receiving_one
    {Y Z:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y][NormedAddCommGroup Z][NormedSpace ℝ Z]
    (H:ClassificationInput (M:=M) (S:=S))(s:ℝ)(m m':M)
    (j K N:Y→SpaceTimeModel)(j' K' N':Z→SpaceTimeModel)(P:Y→Z)(a:Y→ℝ)(y u:Y)
    (hp:j y∈(extChartAt STModel m).target)
    (hq:H.flow.eval s ((extChartAt STModel m).symm (j y))∈(extChartAt STModel m').source)
    (dj:DifferentiableAt ℝ j y)(dk:DifferentiableAt ℝ K y)(dp:DifferentiableAt ℝ P y)
    (dj':DifferentiableAt ℝ j' (P y))(dk':DifferentiableAt ℝ K' (P y))
    (da:DifferentiableAt ℝ a y)(pos:0<a y)
    (cover:(H.stationWrite s m m'∘j)=ᶠ[𝓝 y]j'∘P)
    (plus:∀ᶠ z in 𝓝 y,fderiv ℝ (H.stationWrite s m m') (j z) (K z)=a z • K' (P z))
    (minus:fderiv ℝ (H.stationWrite s m m') (j y) (N y)=(a y)⁻¹ • N' (P y))
    (paired:chartB (coordTensor H.g m') (j' (P y)) (N' (P y)) (K' (P y))≠0):
    let G:=coordTensor H.g m;let G':=coordTensor H.g m'
    fderiv ℝ (Real.log∘a) y u =
       chartB G (j y) (N y) (normCutPullNabla G j K y u) / chartB G (j y) (N y) (K y) -
       chartB G' (j' (P y)) (N' (P y)) (normCutPullNabla G' j' K' (P y) (fderiv ℝ P y u)) /
        chartB G' (j' (P y)) (N' (P y)) (K' (P y)):=by
  intro G G'
  let F:=H.stationWrite s m m';let J:=fderiv ℝ F (j y)
  let A:=chartB G (j y);let B:=chartB G' (j' (P y))
  let L:=N' (P y);let W:=K' (P y);let c:=a y
  let S₀:=normCutPullNabla G j K y u;let S₁:=normCutPullNabla G' j' K' (P y) (fderiv ℝ P y u)
  let d:=fderiv ℝ a y u
  have nz:c≠0:=pos.ne'
  have iso:=H.stationWrite_isometry s m m' hp hq
  have connection:=H.stationWrite_connection_at s m m' hp hq
  have base:F (j y)=j' (P y):=cover.self_of_nhds
  have isom(v w:SpaceTimeModel):B (J v) (J w)=A v w:=by
    have t:=iso.pair v w
    change chartB G' (F (j y)) (J v) (J w)=A v w at t
    rwa [base] at t
  have upper:J (K y)=c • W:=plus.self_of_nhds
  have lower:J (N y)=c⁻¹ • L:=minus
  have native:=translated_physical_connection_moves_between_two_charted_corner_immersions G G' F j (j'∘P) K (K'∘P) a y u dj dk iso.smooth cover connection plus
  rw [EMClassification.WedgeEdge.original_normal_pull_covariant_smul G' (j'∘P) (K'∘P) a y u da (dk'.comp y dp),
      pull_the_actual_native_connection_through_an_arbitrary_angular_coordinate_change G' j' K' P y u dj' dk' dp] at native
  have cross:B L W=A (N y) (K y):=by
    have r:=isom (N y) (K y)
    rw [lower,upper] at r
    change B (c⁻¹ • L) (c • W)=_ at r
    have sc:B (c⁻¹ • L) (c • W)=c⁻¹*(c*B L W):=by
      have outer:B (c⁻¹ • L) (c • W)=c⁻¹*(B L (c • W)):=congrArg (fun t:SpaceTimeModel→L[ℝ]ℝ=>t (c • W)) (B.map_smul c⁻¹ L)
      have inner:B L (c • W)=c*(B L W):=(B L).map_smul c W
      exact outer.trans (congrArg (fun t:ℝ=>c⁻¹*t) inner)
    rw [sc,←mul_assoc,inv_mul_cancel₀ nz,one_mul] at r;exact r
  have row:=isom (N y) S₀
  rw [lower] at row
  have lc:B (c⁻¹ • L) (J S₀)=c⁻¹*B L (J S₀):=congrArg (fun rv:SpaceTimeModel→L[ℝ]ℝ=>rv (J S₀)) (B.map_smul c⁻¹ L)
  rw [lc] at row
  have trans:B L (J S₀)=c*(A (N y) S₀):=by
    rw [←row,←mul_assoc,mul_inv_cancel₀ nz,one_mul]
  have native':d • W+c • S₁=J S₀:=native
  have num:=congrArg (fun v:SpaceTimeModel=>B L v) native'
  change B L (d • W+c • S₁)=B L (J S₀) at num
  simp only [map_add,map_smul,smul_eq_mul,trans] at num
  have lp:HasFDerivAt (Real.log∘a) (c⁻¹ • fderiv ℝ a y) y:=
    (Real.hasDerivAt_log pos.ne').comp_hasFDerivAt y da.hasFDerivAt
  change fderiv ℝ (Real.log∘a) y u=A (N y) S₀/A (N y) (K y)-B L S₁/B L W
  rw [lp.fderiv,←cross]
  change c⁻¹*d=A (N y) S₀/B L W-B L S₁/B L W
  have pn:B L W≠0:=paired
  field_simp [nz,pn]
  linarith only [num]
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_original_stationary_connection_on_the_two_moving_true_normal_frames_gives_the_logarithmic_boost_differential_as_the_source_normal_connection_minus_the_exact_angular_pullback_of_the_receiving_one
