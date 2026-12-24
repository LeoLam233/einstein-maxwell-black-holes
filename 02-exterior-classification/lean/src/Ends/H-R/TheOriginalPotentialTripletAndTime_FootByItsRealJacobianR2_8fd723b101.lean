import C30RSeatEndsEveryPositiveOrdinaryGaussianWedgeKeepsItsActualSymmetricSharpScreenAndStrictDoubleNormalWeightOnTheEntirePhysicalReceivingAngularFootR2
import C30RSeatEndsTheTrueUnequalRindlerBlowupOfASignedDoubleNormalAxisWithItsOwnPositiveAngularMetricIsTheActualStaticComparisonFourTensorWithoutChoosingAnotherScreenR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V" => (ℝ×ℝ×Ω)
local notation "C₄" => c30rTod5CanonicalTravelSlots
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C]


local notation "PC" => 𝓘(ℝ,Ω)
local notation "Bil" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)
variable [IsManifold PC ∞ C]

private theorem realCoordinateChange (i k y:C)(a:y∈(chartAt Ω i).source)(b:y∈(chartAt Ω k).source):
    DifferentiableAt ℝ ((chartAt Ω k)∘(chartAt Ω i).symm) ((chartAt Ω i) y):=by
 let A:=chartAt Ω i
 let B:=chartAt Ω k
 have f:ContMDiffAt PC PC ∞ A.symm (A y):=(contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (A.open_target.mem_nhds (A.map_source a))
 have owns:A.symm (A y)∈B.source:=by rw [A.left_inv a];exact b
 have h:ContMDiffAt PC PC ∞ B (A.symm (A y)):=(contMDiffOn_chart (I:=PC) (x:=k)).contMDiffAt (B.open_source.mem_nhds owns)
 have comp := h.comp (f:=A.symm) (A y) f
 exact (contMDiffAt_iff_contDiffAt.mp comp).differentiableAt (by simp)

/-- The transport data used here concern only the original unmodified
screen, Killing velocity, and the three actual scalar potentials.  Every
canonical matrix coefficient at every parameter is obtained below. -/
theorem the_original_ordinary_angular_screen_and_stationary_velocity_on_the_shared_true_Gaussian_foot_determine_the_literal_transformed_tensor_at_every_parameter_in_the_same_receiving_chart
 (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
 (J:ℝ→ℝ×C→M)(κ T₀:ℝ)(A:∀i:C,ActualNativeGaussianFermiWriter H J κ T₀ i)(R:∀i,OriginalCountedSignedSharpOrdinaryRoom Q adm (A i))
 (i:C)(m:Ω)(xok:m∈(chartAt Ω i).target)(G:Bil)(v:Ω)(ϕ:ℝ×ℝ×ℝ)(s:ℝ)(ss:s∈Icc (0:ℝ) 1):
 let a:=chartAt Ω i;let y:=a.symm m;let b:=chartAt Ω y;let D:=fderiv ℝ (b∘a.symm) m
 let y₀:=c30rTod5LiftArmScreen (b y)
 let β:=c30rTod5GenuineMixedLimitingAngularGram (A y).G (b y)
 let X:=physicalSharpArmAxis ((R y).vel y₀)
 let f:=actualAngularCapCanonicalFactor s (G v v) ϕ.1 ϕ.2.1 ϕ.2.2
 let g:=c30rTod5NativeSharpEndScreen G v (actualAngularCapJitter s)
 let q:=(R i).g s (c30rTod5LiftArmScreen m)
 y∈(R i).near → ϕ=((R y).electric y₀,(R y).magnetic y₀,(R y).twist y₀) →
 (∀p p':Ω,G p p'=β (D p) (D p')) → D v=X →
 (∀k l:Ix4,q k l=f*((eAxis k 0*eAxis l 1+eAxis k 1*eAxis l 0)/2+g (eAxis k 2,eAxis k 3) (eAxis l 2,eAxis l 3))) ∧
 ∀μ ν κ':ℝ,∀w:E,let D':=normalizedRindlerShapeJacobian (actualTwoRatioRindlerShape μ ν κ') w
 D'.transpose*q*D'=c30rTod5RindlerStationaryPhysicalMatrix (2*μ*ν*q 0 1) (κ'*w 1) (actualRindlerAngularBlock q) 0:=by
 intro a y b D y₀ β X f g q near trace basis vel
 have ya:y∈a.source:=a.map_target xok
 have by':y∈b.source:=mem_chart_source _ _
 have back:a y=m:=a.right_inv xok
 have fs:DifferentiableAt ℝ (b∘a.symm) (a y):=realCoordinateChange i y y ya by'
 have orig:=the_genuine_ordinary_two_axis_signed_canonical_metric_at_its_own_physical_label_has_a_strict_positive_screen_and_a_single_positive_double_normal_coefficient_as_an_actual_bilinear_form H adm Q J κ T₀ y (A y) (R y) s ss
 let origf:=actualAngularCapCanonicalFactor s (β X X) ((R y).electric y₀) ((R y).magnetic y₀) ((R y).twist y₀)
 have factor:f=origf:=by
   unfold f;rw [trace,basis,vel] <;> rfl
 have same(v₁ v₂:Ω):g v₁ v₂=(c30rTod5NativeSharpEndScreen β X (actualAngularCapJitter s)) (D v₁) (D v₂):=by
   change G v₁ v₂-c30rTod5NativeEndRankCoefficient _ (G v v)*(G v v₁*G v v₂)=_
   rw [basis,basis,basis,basis,vel];rfl
 have written(k l:Ix4):q k l=f*((eAxis k 0*eAxis l 1+eAxis k 1*eAxis l 0)/2+g (eAxis k 2,eAxis k 3) (eAxis l 2,eAxis l 3)):=by
   have eq:=the_original_canonical_four_tensor_on_two_ordinary_Gaussian_material_charts_recharts_at_every_true_joint_angular_foot_by_the_actual_two_normal_and_two_angular_columns H adm Q J κ T₀ (A i) (A y) (R i) (R y) y near (R y).center fs s ss (eAxis k) (eAxis l)
   rw [chartB_axes,back] at eq
   have eq':=orig.2.2.2 (actualMixedBothNormalAngularColumn D (eAxis k)) (actualMixedBothNormalAngularColumn D (eAxis l))
   change q k l=_ at eq
   rw [eq,eq',factor,same]
   change origf/2*(eAxis k 0*eAxis l 1+eAxis k 1*eAxis l 0)+origf*((c30rTod5NativeSharpEndScreen β X (actualAngularCapJitter s)) (D (eAxis k 2,eAxis k 3)) (D (eAxis l 2,eAxis l 3)))=_
   ring
 refine ⟨written,?_⟩
 obtain ⟨_,all⟩:=the_true_physical_signed_ordinary_horizon_screen_transports_to_every_angular_foot_of_its_own_receiving_room_without_a_second_chosen_cap_or_an_external_positive_metric H adm Q J κ T₀ A R i {m} (fun n hn=>by simpa only [Set.mem_singleton_iff.mp hn] using And.intro xok near)
 obtain ⟨h,hp,B,sym,po,read⟩:=all s ss m (Set.mem_singleton _)
 intro μ ν κ' w
 exact (the_two_ratio_receiving_Jacobian_of_the_actual_split_angular_axis_reads_the_true_static_pressure_comparison_matrix_with_its_original_positive_screen q h B hp sym po read).2.2.2 μ ν κ' w
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_ordinary_angular_screen_and_stationary_velocity_on_the_shared_true_Gaussian_foot_determine_the_literal_transformed_tensor_at_every_parameter_in_the_same_receiving_chart
