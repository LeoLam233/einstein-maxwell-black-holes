import C30RSeatEndsEveryTrueCountedTerminalPaysTheCompleteActualSharpMetricFamilyOfItsOwnCapAtTheSameOriginalClockAndUnchangedZeroTimeEventsInAllFourCasesR4
import C30RSeatEndsTheActualLogRatioClockInEachGenuineNondegenerateRindlerWriterReadsItsExactScaledCovectorEvenOnTheUnequalOrdinaryClockZeroAxesR2
namespace EMClassification.C30RSeatEnds
open Set Filter Topology Function ClassificationInput Tod4 Tod3.ChartCovariance
open scoped Manifold Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C K:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][TopologicalSpace K]

theorem the_clock_of_the_same_counted_ordinary_positive_gaussian_arm_really_is_the_log_ratio_in_its_native_signed_coordinates_up_to_one_fixed_affine_constant
 [ChartedSpace Ω C] (up:Bool)(κ:ℝ)(kp:0<κ)(J:ℝ→ℝ×C→M)(t:M→ℝ)(w:ℝ)
 (clock:∀r∈Ioo (0:ℝ) w,∀v y,t (J r (v,y))=orientedStationaryTime up (v-(2*κ)⁻¹*Real.log r))
 (i:C)(z:E)(az:0<z 0)(bz:0<z 1)(rad:κ*z 0*z 1/2<w):
 let σ:=orientedStationaryTime up 1
 let b:= -(σ/(2*κ))*Real.log (κ/2)
 σ^2=1 ∧ t∘actualArmSpacetimeRead J κ i=ᶠ[𝓝 z] fun x=>b+(σ/(2*κ))*(Real.log (x 0)-Real.log (x 1)):=by
 intro σ b
 have sign:σ^2=1:=by cases up <;>norm_num [σ,orientedStationaryTime]
 refine ⟨sign,?_⟩
 have atA:∀ᶠ x:E in 𝓝 z,0<x 0:=(axisRead 0).continuous.continuousAt.tendsto.eventually (Ioi_mem_nhds az)
 have atB:∀ᶠ x:E in 𝓝 z,0<x 1:=(axisRead 1).continuous.continuousAt.tendsto.eventually (Ioi_mem_nhds bz)
 have cc:Continuous (fun x:E=>κ*x 0*x 1/2):=((continuous_const.mul (axisRead 0).continuous).mul (axisRead 1).continuous).div_const 2
 have rr:∀ᶠ x:E in 𝓝 z,κ*x 0*x 1/2<w:=cc.continuousAt.tendsto.eventually (Iio_mem_nhds rad)
 filter_upwards [atA,atB,rr] with x a c lim
 change t (J (κ*x 0*x 1/2) (Real.log (x 0)/κ,(chartAt Ω i).symm (x 2,x 3)))=_
 rw [clock _ ⟨by positivity,lim⟩]
 have loga:Real.log (κ*x 0*x 1/2)=Real.log (κ/2)+Real.log (x 0)+Real.log (x 1):=by
   rw [show κ*x 0*x 1/2=κ/2*x 0*x 1 by ring,Real.log_mul (mul_pos (half_pos kp) a).ne' c.ne',Real.log_mul (half_pos kp).ne' a.ne']
 rw [loga]
 have sgn(v:ℝ):orientedStationaryTime up v=σ*v:=by cases up <;>simp [σ,orientedStationaryTime]
 rw [sgn]
 dsimp only [b];field_simp [kp.ne'] <;>ring

theorem the_actual_wholly_or_partly_attained_two_normal_writer_reads_its_own_material_clock_as_the_log_ratio_on_the_same_open_physical_quadrant
 (H:ClassificationInput (M:=M) (S:=S))(Y:Ω×K→M)(X:ℝ→ℝ→C→M)(mark:C→K)(onto:Surjective mark)
 (κ η:ℝ)(ep:0<η)(t:M→ℝ)
 (same:∀u v,(u,v)∈truePositiveNormalSquare η→∀y,X u v y=Y ((u,v),mark y))
 (clock:∀u v,0<u→0<v→Real.sqrt (u*v)<η→∀y,t (X u v y)=(Real.log u-Real.log v)/(2*κ))
 {i:K}(A:OriginalCountedPhysicalRindlerPatch H Y κ i)(z:E)(zh:z∈A.O)(za:z 0∈Ioo (0:ℝ) η)(zb:z 1∈Ioo (0:ℝ) η):
 t∘A.X=ᶠ[𝓝 z] fun w=>0+((1:ℝ)/(2*κ))*(Real.log (w 0)-Real.log (w 1)):=by
 have nO:(A.O:Set E)∈𝓝 z:=A.O.isOpen.mem_nhds zh
 have n0:∀ᶠ w:E in 𝓝 z,w 0∈Ioo (0:ℝ) η:=(axisRead 0).continuous.continuousAt.tendsto (isOpen_Ioo.mem_nhds za)
 have n1:∀ᶠ w:E in 𝓝 z,w 1∈Ioo (0:ℝ) η:=(axisRead 1).continuous.continuousAt.tendsto (isOpen_Ioo.mem_nhds zb)
 filter_upwards [nO,n0,n1] with w wo a b
 obtain ⟨y,ey⟩:=onto (A.θ.symm (w 2,w 3))
 have pos:=((A.positive_room w wo a.1 b.1).2.2.1)
 have sm:Real.sqrt (w 0*w 1)<η:=(Real.sqrt_lt' ep).2 (by rw [pow_two];exact mul_lt_mul'' a.2 b.2 a.1.le b.1.le)
 change t (A.X w)=_
 rw [pos,←ey,←same (w 0) (w 1) ⟨a,b⟩ y,clock _ _ a.1 b.1 sm]
 ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_clock_of_the_same_counted_ordinary_positive_gaussian_arm_really_is_the_log_ratio_in_its_native_signed_coordinates_up_to_one_fixed_affine_constant
#print axioms EMClassification.C30RSeatEnds.the_actual_wholly_or_partly_attained_two_normal_writer_reads_its_own_material_clock_as_the_log_ratio_on_the_same_open_physical_quadrant
