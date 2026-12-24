import C30RSeatEndsEveryAngularFootOfTheSameCanonicalMixedRindlerCapReadsTheActualParameterDependentNormalAndTwoScreenBlocksDirectlyInTheInstalledNativeReceivingRoomR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


/-- A true overlap of two physical receivers transports the strictly positive
screen at the second receiver's own center.  The inverse derivative is paid
by the genuine two-chart inverse germ, not postulated as an invertible matrix. -/
theorem the_original_signed_rindler_screen_is_strictly_positive_at_every_physical_mark_in_each_genuine_receiving_chart
 (H:ClassificationInput (M:=M) (S:=S))(G:Ω×C→M)(κ:ℝ){i y:C}
 (A:OriginalCountedPhysicalRindlerPatch H G κ i)(B:OriginalCountedPhysicalRindlerPatch H G κ y)(ya:y∈A.near)
 (fs:DifferentiableAt ℝ (B.θ∘A.θ.symm:Ω→Ω) (A.θ y))
 (ks:DifferentiableAt ℝ (A.θ∘B.θ.symm:Ω→Ω) (B.θ y)):
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.g (A.θ y)
 (∀u v,γ u v=γ v u) ∧ ∀u,u≠0→0<γ u u:=by
 intro γ
 let f:=B.θ∘A.θ.symm
 let k:=A.θ∘B.θ.symm
 have a:y∈A.θ.source:=A.use ya
 have b:y∈B.θ.source:=B.use B.center
 have f0:f (A.θ y)=B.θ y:=congrArg B.θ (A.θ.left_inv a)
 have kk:DifferentiableAt ℝ k (f (A.θ y)):=f0.symm ▸ ks
 have back:k∘f=ᶠ[𝓝 (A.θ y)]id:=by
   have ac:ContinuousAt (A.θ.symm:Ω→C) (A.θ y):=A.θ.continuousAt_symm (A.θ.map_source a)
   have nb:B.θ.source∈𝓝 (A.θ.symm (A.θ y)):=by rw [A.θ.left_inv a];exact B.θ.open_source.mem_nhds b
   filter_upwards [A.θ.open_target.mem_nhds (A.θ.map_source a),ac.preimage_mem_nhds nb] with x xt xb
   change A.θ (B.θ.symm (B.θ (A.θ.symm x)))=x
   rw [B.θ.left_inv xb,A.θ.right_inv xt]
 let D:=fderiv ℝ f (A.θ y)
 have comp:(fderiv ℝ k (f (A.θ y))).comp D=ContinuousLinearMap.id ℝ Ω:=by
   calc
    _=fderiv ℝ (k∘f) (A.θ y):=(kk.hasFDerivAt.comp _ fs.hasFDerivAt).fderiv.symm
    _=fderiv ℝ id (A.θ y):=back.fderiv_eq
    _= _:=fderiv_id
 obtain ⟨_,sy,_⟩:=c30rTod5_the_single_true_mixed_rindler_chart_writes_a_smooth_symmetric_screen_positive_at_its_own_original_label H G κ A
 obtain ⟨_,_,pb⟩:=c30rTod5_the_single_true_mixed_rindler_chart_writes_a_smooth_symmetric_screen_positive_at_its_own_original_label H G κ B
 refine ⟨sy y ya,?_⟩
 intro u hu
 have du:D u≠0:=by
   intro dz
   have eq: (fderiv ℝ k (f (A.θ y))) (D u)=u:=congrArg (fun T:Ω→L[ℝ]Ω=>T u) comp
   rw [dz,map_zero] at eq
   exact hu eq.symm
 have gram:c30rTod5GenuineMixedLimitingAngularGram B.g (B.θ y) (D u) (D u)=γ u u:=
   c30rTod5_two_actual_mixed_rindler_charts_have_the_same_intrinsic_angular_gram_at_each_actual_shared_label H G κ A B y ya B.center fs u u
 exact gram ▸ pb (D u) du
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_signed_rindler_screen_is_strictly_positive_at_every_physical_mark_in_each_genuine_receiving_chart
